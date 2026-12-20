"""Replay just the 36 Init-only modules without Mathlib or Lake."""
from pathlib import Path
import os, subprocess, tempfile, shutil
if not __debug__: raise RuntimeError("keep assertions enabled")
src=Path(__file__).resolve().parent/'lean'
mods=['T4W%02d'%i for i in range(35)]+['T4Witness']
os.environ['ELAN_TOOLCHAIN']=(src/'lean-toolchain').read_text().strip()
with tempfile.TemporaryDirectory(prefix='cert-t4-') as tmp:
    wd=Path(tmp)
    os.environ['LEAN_PATH']=str(wd)
    def run(*args):
        s=subprocess.check_output(['lean','-j1','-s16384',*args],cwd=wd,stderr=subprocess.STDOUT).decode('utf8')
        assert 'warning:' not in s and 'sorryAx' not in s
        print(s,flush=True)
        return s
    run('--version')
    for m in mods:
        f=m+'.lean'
        shutil.copyfile(src/f,wd/f)
        print('compile',m,flush=True)
        run('-o',m+'.olean',f)
    shutil.copyfile(src/'ReplayT4.lean',wd/'ReplayT4.lean')
    (wd/'plan').write_text('\n'.join(['Init']+['+'+m for m in mods]),encoding='utf8')
    assert 'done 36 modules, 261 entries' in run('--run','ReplayT4.lean','plan')

