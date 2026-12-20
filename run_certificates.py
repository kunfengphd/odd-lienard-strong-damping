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
with tempfile.TemporaryDirectory(prefix='t4-enclosures-') as td:
    p=run('check_p.c',Path(td)/'p.exe')
    print(p,end='',flush=True)
    assert '384 intervals, 550664 steps' in p
    w=run('deep/window.cpp',Path(td)/'window.exe')
    print(w,end='',flush=True)
    for i,(a,b) in enumerate([(128,56401),(182,103600),(256,113215)],1):
        assert f'window {i} proved: {a} boxes, {b} steps' in w

    for m,ps,ws in [(4,(514,1210661),[(65,47187),(27,22480),(23,13286)]),
                    (6,(1006,2913130),[(33,31530),(32,39158),(152,168797)])]:
        print('Checking order',m,flush=True)
        p=run(f'check_p{m}.c',Path(td)/f'p{m}.exe')
        print(p,end='',flush=True)
        assert f'{ps[0]} intervals, {ps[1]} steps' in p
        w=run(f'profile/window{m}.cpp',Path(td)/f'window{m}.exe')
        print(w,end='',flush=True)
        for i,(a,b) in enumerate(ws,1):
            assert f'window {i} proved: {a} boxes, {b} steps' in w
    print('The first six programs passed. Displayed decimals are rounded diagnostics.')

    # Checking the eight additional programs
    tests=[(8, (1004, 2783786), [(44, 69179), (82, 154724), (224, 378204)]), (10, (1583, 4872634), [(46, 82418), (126, 265065), (293, 579414)]), (12, (2522, 8057359), [(46, 88716), (120, 212934), (393, 776539)]), (14,(3678,12356534),[(62,174818),(190,522452),(667,1970332)])]
    for m,cs,ws in tests:
        print('Checking order',m,flush=True)
        s=run(f'early/check_p{m}.c',Path(td)/f'p{m}.exe')
        print(s,end='',flush=True)
        assert f'{cs[0]} intervals, {cs[1]} steps, all strict tests passed' in s
        w=run(f'late/window{m}.cpp',Path(td)/f'w{m}.exe')
        print(w,end='',flush=True)
        for i,(count,steps) in enumerate(ws,1):
            assert f'window {i} proved: {count} boxes, {steps} steps' in w
    print("All fourteen programs passed. Displayed decimals are rounded diagnostics.")
