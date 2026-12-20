"""Build and check the terminal-arc enclosures on a binary64 host."""
from pathlib import Path
import os, shutil, subprocess, tempfile, sys
if not __debug__ or sys.float_info.mant_dig != 53 or sys.float_info.rounds!=1:
    raise RuntimeError('Run Python with assertions on a binary64 round-to-nearest host.')
root=Path(__file__).resolve().parent
def run(src,exe):
    flags=['-O3','-ffp-contract=off','-fno-fast-math']
    cpp=src.endswith('.cpp')
    if cpp:flags+=['-std=c++17','-fno-exceptions','-fno-rtti']
    default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.34.0-rc2'
    if os.name=='nt' and (default/'bin/clang.exe').exists():
        cc=[str(default/'bin/clang.exe'),f'--sysroot={default}','-fuse-ld=lld',f'-L{default}/lib']
        if cpp:cc+=['-x','c++']
        os.environ['PATH']=str(default/'bin')+os.pathsep+os.environ['PATH']
    else:
        name='CXX' if cpp else 'CC'
        cc=[os.getenv(name) or shutil.which('clang++' if cpp else 'clang') or ('g++' if cpp else 'gcc')]
    subprocess.run([*cc,*flags,str(root/src),'-o',str(exe)],check=True)
    return subprocess.check_output([str(exe)],text=True)
with tempfile.TemporaryDirectory(prefix='t4-uniform-') as td:
    for name in ['negative/negative16.py','positive/make_incoming.py','engineering/impact.py']:
        print(name,flush=True)
        table=root/'positive/incoming.h'
        h=table.read_text('ascii')
        f=root/name
        subprocess.run([sys.executable,'-B',f.name],cwd=f.parent,check=True)
        assert table.read_text('ascii')==h
    more=run('positive/directed.cpp',Path(td)/'strict.exe')
    print('Per-operation enclosures',more,flush=True)
    assert more.strip()==(root/'positive/directed.log').read_text('ascii').strip()
    print('Grouped roundoff bounds',flush=True)
    s=run('positive/pos7.cpp',Path(td)/'positive.exe')
    print(s,flush=True)
    assert s.strip()==(root/'positive/pos7.log').read_text('ascii').strip()
    assert '35368 boxes, 16386668 nodes' in s
    import re
    rows=re.findall(r'm=(\d+)\.\.(\d+) boxes=(\d+) cells=(\d+) max ratio=([.0-9]+)',s)
    assert [m for a,b,*_ in rows for m in range(int(a),int(b)+1,2)]==list(range(16,1000,2))
    assert all(float(row[-1])<.96875 for row in rows)
    assert sum(int(row[2]) for row in rows)==35368
    assert sum(int(row[3]) for row in rows)==16386668
    print('All 492 even orders covered in',len(rows),'groups.')
