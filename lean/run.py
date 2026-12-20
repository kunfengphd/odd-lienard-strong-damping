"""Build from source, query axioms, and replay declarations in a fresh kernel."""
from pathlib import Path
import os, subprocess, sys, shutil, tempfile
src=Path(__file__).resolve().parent
os.environ['ELAN_TOOLCHAIN']=(src/'lean-toolchain').read_text().strip()
if not __debug__:raise RuntimeError("Run Python with assertions enabled.")
pkg=Path(os.environ.get('T4_PACKAGES',src.parent/'.lake'/'packages')).expanduser().resolve()
if not (pkg/'mathlib'/'.lake/build/lib/lean').is_dir():
    raise SystemExit('Set T4_PACKAGES to the .lake/packages directory of a project with the pinned Mathlib build.')
deps=[p/'.lake/build/lib/lean' for p in pkg.iterdir() if (p/'.lake/build/lib/lean').is_dir()]
assert (pkg/'mathlib'/'.lake/build/lib/lean').is_dir()
with tempfile.TemporaryDirectory(prefix='t4-lean-') as tmp:
    wd=Path(tmp)
    os.environ['LEAN_PATH']=os.pathsep.join(str(p) for p in [wd,*deps])
    mods=sorted((p.stem for p in src.glob('T4*.lean')),key=lambda x:(x=='T4Wide',x!='T4Envelope',x))
    if len(sys.argv)>1:mods=sys.argv[1:]
    base=set()
    def run(*args):
        r=subprocess.run(['lean','-j1','-s16384',*args],cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=r.stdout.decode('utf8','replace')
        print(out,flush=True)
        if r.returncode:
            print('lean exit',r.returncode,flush=True)
            sys.exit(1)
        assert 'sorryAx' not in out and 'warning:' not in out
    run('--version')
    for m in [*mods,'ReplayT4']:
        f=src/(m+'.lean')
        shutil.copyfile(f,wd/f.name)
        if m=='ReplayT4':continue
        print('compile',m,flush=True)
        for s in f.read_text('utf8').splitlines():
            if s.startswith('import '):base.add(s[7:].strip())
        run('-o',m+'.olean',m+'.lean')
    (wd/'plan').write_text('\n'.join(sorted(base-set(mods))+['+'+m for m in mods]),encoding='utf8')
    run('--run','ReplayT4.lean','plan')
