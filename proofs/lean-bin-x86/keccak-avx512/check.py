#!/usr/bin/env python3
"""End-to-end check of the x86-64 AVX-512 fixture and ported KeccakAvx binary proof.

    python3 -I -B proofs/lean-bin-x86/keccak-avx512/check.py [--skip-build] [--skip-negative]

1. builds this repo's keccak AVX-512 fixture twice (two target directories) and requires identical
   ELFs whose loaded image, code, .rodata and instruction count match fixture.json["fixture_build"];
2. verifies KeccakAvx/Code.lean's embedded code/rodata bytes match the pinned reference ELF hashes
   in fixture.json["proved_reference_elf"] (ported slhdsa::shake256::stream_x86::absorb);
3. requires the KeccakAvx/Spec.lean block to appear verbatim in proofs/lean/Spec/Shake256.lean;
4. builds the Lean project and audits the axioms of the headline theorems;
5. rejects sorry / native_decide / bv_decide / axiom declarations in the sources;
6. negative controls: verifies an unmutated temp copy with absolute Janus path builds cleanly,
   then asserts mutated code bytes, mutated .rodata, and mutated spec rotation each fail inside
   a KeccakAvx module.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/keccak-avx512-x86-fixture'
HEADLINE = [
    'KeccakAvx.absorb_correct',
    'KeccakAvx.absorb_nonvacuous',
    'KeccakAvx.runA_sound',
    'KeccakAvx.aexec_sound',
    'KeccakAvx.checkB_ok',
    'KeccakAvx.eval_roundE25',
    'KeccakAvx.E.norm_eval',
    'KeccakAvx.prefix_steps',
    'KeccakAvx.code_length',
    'KeccakAvx.fetch_at',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s', re.M)
DEP_ERR = re.compile(r'no such file|cannot find|failed to resolve|unknown package|invalid path', re.I)

failures = []

def step(name, ok, detail=''):
    print(('PASS ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''), flush=True)
    if not ok:
        failures.append(name)

def run(cmd, cwd=HERE, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, **kw)

def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()

def parse_lean_bytes(src, name):
    m = re.search(r'def %s : List Nat := \[(.*?)\]' % re.escape(name), src, re.S)
    if not m:
        raise RuntimeError(f'def {name} not found in Code.lean')
    return bytes(int(t, 16) for t in re.findall(r'0x[0-9a-fA-F]{2}', m.group(1)))

def resolve_janus_dir():
    for cand in (
        os.path.join(HERE, '..', '..', '.tools', 'Janus'),
        '/home/hand/pyramid-workspace/tools/Janus',
    ):
        real = os.path.realpath(cand)
        if os.path.isdir(real) and os.path.isfile(os.path.join(real, 'lakefile.toml')):
            return real
    raise RuntimeError('Could not resolve Janus directory')

def prepare_temp_copy(janus_abs, prefix):
    d = tempfile.mkdtemp(prefix=prefix)
    for x in ['KeccakAvx', 'KeccakAvx.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
        src = os.path.join(HERE, x)
        dst = os.path.join(d, x)
        (shutil.copytree if os.path.isdir(src) else shutil.copy)(src, dst)
    lf_path = os.path.join(d, 'lakefile.toml')
    lf_src = open(lf_path, 'r', encoding='utf-8').read()
    lf_new = lf_src.replace('../../.tools/Janus', janus_abs)
    assert lf_new != lf_src, 'lakefile.toml did not contain expected relative Janus path'
    open(lf_path, 'w', encoding='utf-8').write(lf_new)

    lm_path = os.path.join(d, 'lake-manifest.json')
    lm_data = json.loads(open(lm_path, 'r', encoding='utf-8').read())
    patched = False
    for pkg in lm_data.get('packages', []):
        if pkg.get('name') == 'janus' and pkg.get('type') == 'path':
            pkg['dir'] = janus_abs
            patched = True
    assert patched, 'lake-manifest.json did not contain path package janus'
    open(lm_path, 'w', encoding='utf-8').write(json.dumps(lm_data, indent=2) + '\n')

    os.makedirs(os.path.join(d, '.lake'))
    shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(d, '.lake', 'build'))
    pkgs_src = os.path.join(HERE, '.lake', 'packages')
    if os.path.exists(pkgs_src):
        os.symlink(pkgs_src, os.path.join(d, '.lake', 'packages'))
    return d

def extract_failing_modules(output, mod_root):
    after = re.search(r'Some required targets logged failures:\n(.*)', output, re.S)
    if after:
        listed = re.findall(r'^- (' + re.escape(mod_root) + r'(?:\.\w+)*)', after.group(1), re.M)
        if listed:
            return listed
    mods = []
    for pat in (
        r'^- (' + re.escape(mod_root) + r'(?:\.\w+)*)',
        r'Building (' + re.escape(mod_root) + r'(?:\.\w+)*)',
        r'error:.*\b(' + re.escape(mod_root) + r'(?:/\w+)*\.lean)',
    ):
        for m in re.findall(pat, output, re.M):
            norm = m.replace('.lean', '').replace('/', '.')
            if norm not in mods:
                mods.append(norm)
    return mods

def main():
    args = set(sys.argv[1:])
    fx_all = json.load(open(os.path.join(HERE, 'fixture.json')))
    fx_build = fx_all['fixture_build']
    fx_ref = fx_all['proved_reference_elf']
    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)

    # 1. reproducible build of this repo's keccak AVX-512 fixture
    if '--skip-build' not in args:
        r1 = run(['./build.sh'])
        tmp = tempfile.mkdtemp(prefix='keccak-avx512-target-')
        r2 = run(['./build.sh', tmp])
        ok = r1.returncode == 0 and r2.returncode == 0
        if not ok:
            print(r1.stderr[-2000:], r2.stderr[-2000:])
        h1 = sha(elf) if ok else None
        h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
        shutil.rmtree(tmp, ignore_errors=True)
        step('reproducible fixture build (keccak AVX-512)', ok and h1 == h2, '%s / %s' % (h1, h2))
    if os.path.exists(elf):
        info = load_elf(elf)
        step('fixture load image sha256', info['load_sha256'] == fx_build['load_sha256'], info['load_sha256'])
        step('fixture symbol/size',
             info['sym_addr'] == int(fx_build['symbol_addr'], 16) and len(info['code']) == fx_build['code_bytes'],
             '%s @ %#x, %d bytes' % (info['symbol'], info['sym_addr'], len(info['code'])))
        step('fixture code/rodata sha256',
             info['code_sha256'] == fx_build['code_sha256'] and info['rodata_sha256'] == fx_build['rodata_sha256'])
        od = run(['objdump', '-d', '--start-address=%#x' % info['sym_addr'],
                  '--stop-address=%#x' % (info['sym_addr'] + len(info['code'])), elf])
        n_insn = len(re.findall(r'^\s+[0-9a-f]+:\t[0-9a-f ]+\t\S', od.stdout, re.M)) if od.returncode == 0 else -1
        step('fixture instruction count (objdump)', n_insn == fx_build['instructions'], str(n_insn))

    # 2. Verify KeccakAvx/Code.lean matches pinned proved_reference_elf hashes
    code_src = open(os.path.join(HERE, 'KeccakAvx', 'Code.lean')).read()
    ref_code = parse_lean_bytes(code_src, 'code')
    ref_rodata = parse_lean_bytes(code_src, 'rodata')
    ref_code_sha = hashlib.sha256(ref_code).hexdigest()
    ref_rodata_sha = hashlib.sha256(ref_rodata).hexdigest()
    step('KeccakAvx/Code.lean pinned reference hashes (slhdsa::shake256::stream_x86::absorb)',
         len(ref_code) == fx_ref['code_bytes'] and len(ref_rodata) == fx_ref['rodata_bytes']
         and ref_code_sha == fx_ref['code_sha256'] and ref_rodata_sha == fx_ref['rodata_sha256'],
         'code=%s (%d B), rodata=%s (%d B)' % (ref_code_sha[:12], len(ref_code), ref_rodata_sha[:12], len(ref_rodata)))
    with tempfile.NamedTemporaryFile(suffix='.bin', delete=False) as tf:
        tf.write(ref_code)
        tmp_bin = tf.name
    try:
        od_ref = run(['objdump', '-D', '-b', 'binary', '-m', 'i386:x86-64', tmp_bin])
        n_ref = len(re.findall(r'^\s+[0-9a-f]+:\t[0-9a-f ]+\t\S', od_ref.stdout, re.M)) if od_ref.returncode == 0 else -1
    finally:
        os.unlink(tmp_bin)
    step('KeccakAvx/Code.lean instruction count (objdump)', n_ref == fx_ref['instructions'], str(n_ref))

    # 3. Spec verbatim
    spec = open(os.path.join(HERE, 'KeccakAvx', 'Spec.lean')).read()
    m = re.search(r'-- BEGIN VERBATIM\n(.*?)-- END VERBATIM', spec, re.S)
    repo_spec = open(os.path.join(REPO, 'lean', 'Spec', 'Shake256.lean')).read().splitlines()
    ok = m is not None
    if ok:
        pos = 0
        for line in m.group(1).splitlines():
            if not line.strip():
                continue
            try:
                pos = repo_spec.index(line, pos) + 1
            except ValueError:
                ok = False
                print('  not in repository spec (in order):', line)
                break
    step('Spec.lean block verbatim in lean/Spec/Shake256.lean', ok)

    # 4. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=3600)
    step('lake build', r.returncode == 0 and 'error' not in r.stdout.lower().replace('errors: 0', ''),
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('import KeccakAvx\n' + ''.join('#print axioms %s\n' % t for t in HEADLINE))
        aux = f.name
    r = run(['lake', 'env', 'lean', aux], timeout=600)
    os.unlink(aux)
    joined_out = re.sub(r'\s+', ' ', r.stdout)
    found = {}
    for t in HEADLINE:
        mm = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), joined_out)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), joined_out)
        found[t] = set(a.strip() for a in mm.group(1).split(',') if a.strip()) if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit', ok, '; '.join('%s: %s' % (k.split('.')[-1], sorted(v) if v is not None else '?')
                                       for k, v in found.items()))

    # 5. forbidden constructs
    bad = []
    srcs = [os.path.join('KeccakAvx', fn) for fn in sorted(os.listdir(os.path.join(HERE, 'KeccakAvx')))] + ['KeccakAvx.lean']
    for fn in srcs:
        src = open(os.path.join(HERE, fn)).read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 6. negative controls
    if '--skip-negative' not in args:
        janus_abs = resolve_janus_dir()
        d_base = prepare_temp_copy(janus_abs, 'keccak-avx512-base-')
        try:
            rb = run(['lake', 'build'], cwd=d_base, timeout=3600)
            base_ok = rb.returncode == 0
            detail = rb.stdout.strip().splitlines()[-1] if rb.stdout.strip() else rb.stderr[-400:]
            step('negative control baseline (unmutated temp build)', base_ok, detail)
        finally:
            shutil.rmtree(d_base, ignore_errors=True)

        def mutate_code(s, name, idx):
            start = s.index('def %s : List Nat := [' % name)
            end = s.index(']', start)
            body = s[start:end]
            toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
            t = toks[idx]
            v = int(t.group(), 16) ^ 0x01
            body = body[:t.start()] + '0x%02x' % v + body[t.end():]
            return s[:start] + body + s[end:]

        controls = [
            ('code byte ~600 flipped (loop body)', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'code', 600)),
            ('code byte ~200 flipped (preamble)', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'code', 200)),
            ('rodata permutation index flipped', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'rodata', 0)),
            ('spec rotation changed', 'KeccakAvx/Spec.lean', lambda s: s.replace('#[0,1,62,28,27,', '#[0,1,61,28,27,', 1)),
        ]
        for name, path, fn in controls:
            d = prepare_temp_copy(janus_abs, 'keccak-avx512-neg-')
            try:
                p = os.path.join(d, path)
                s = open(p, 'r', encoding='utf-8').read()
                s2 = fn(s)
                assert s2 != s, name
                open(p, 'w', encoding='utf-8').write(s2)
                r = run(['lake', 'build'], cwd=d, timeout=3600)
                combined = r.stdout + '\n' + r.stderr
                fail_mod = extract_failing_modules(combined, 'KeccakAvx')
                is_dep_err = bool(DEP_ERR.search(combined))
                ctrl_ok = (r.returncode != 0) and bool(fail_mod) and (not is_dep_err)
                step('negative control: ' + name, ctrl_ok,
                     'build fails in %s' % ','.join(fail_mod) if fail_mod else combined[-300:].strip())
            finally:
                shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1

if __name__ == '__main__':
    sys.exit(main())
