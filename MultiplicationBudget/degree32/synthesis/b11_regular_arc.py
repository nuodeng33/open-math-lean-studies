"""Verify regular real B inverses on the whole w=11 quadratic-arc family.

Usage: python -B b11_regular_arc.py [--clang PATH]
Needs Clang with signed _BitInt(256); compilation occurs in a temporary directory.
The archive contains quadratic predictors only. No NumPy or solver is required.
"""
import argparse
import ctypes
from fractions import Fraction
import lzma
import math
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


ROOT=Path(__file__).resolve().parent
RECORD=struct.Struct('<dddBB105d')


def wire_header():
    """Generate the actual scalar coefficient tape for the six raw gates."""
    nodes=[('one',0,0)]*2+[('param',j,0) for j in range(35)]
    cache={}
    def op(kind,i,j):
        i,j=sorted((i,j))
        if kind=='+':
            if i==0:return j
        else:
            if i==0:return 0
            if i==1:return j
        key=(kind,i,j)
        if key not in cache:
            cache[key]=len(nodes);nodes.append(key)
        return cache[key]
    def add(a,b):
        out=a[:]
        for j,c in enumerate(b):out[j]=op('+',out[j],c)
        return out
    def scale(a,b):return [op('*',v,b) for v in a]
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):out[i+j]=op('+',out[i+j],op('*',u,v))
        return out
    bank=[[1],[0,1]]
    pos=2
    for heads in ((1,1),(2,2),(3,3),(3,4),(4,5),(5,6)):
        factors=[]
        for h in heads:
            f=bank[h][:]
            for j in range(1,h):
                f=add(f,scale(bank[j],pos));pos+=1
            factors.append(f)
        bank.append(mul(*factors))
    out=[0]*33
    for f in bank:out=add(out,scale(f,pos));pos+=1
    assert pos==37 and [len(f)-1 for f in bank]==[0,1,2,4,8,12,20,32]
    def table(key,items):
        return 'static const int '+key+'[]={'+','.join(map(str,items))+'};'
    return '\n'.join([table('L',[i for _,i,_ in nodes]),table('R',[j for _,_,j in nodes]),
                      table('OP',[int(k=='*') for k,_,_ in nodes]),table('OUT',out),
                      f'#define N {len(nodes)}',''])


def compile_kernel(tmp,clang):
    tmp=Path(tmp)
    (tmp/'wire_tape.h').write_text(wire_header(),encoding='ascii')
    lib=tmp/('verify.dll' if os.name=='nt' else 'verify.so')
    cmd=[clang,'-shared','-O3','-fno-builtin','-ffp-contract=off','-I',str(tmp)]
    if os.name=='nt':cmd+=['-mno-stack-arg-probe','-nostdlib','-Wl,--entry,entry']
    else:cmd+=['-fPIC']
    subprocess.run(cmd+['-o',str(lib),str(ROOT/'b11_arc_kernel.c')],check=True)
    return lib


def replay_lib(path):
    native=ctypes.CDLL(str(path))
    f=native.verify_tile
    dp=ctypes.POINTER(ctypes.c_double);ip=ctypes.POINTER(ctypes.c_int)
    f.argtypes=[dp,ip,dp,dp,ctypes.c_double]
    f.restype=ctypes.c_int
    data=lzma.decompress((ROOT/'b11_regular_arc.xz').read_bytes())
    assert data[:8]==b'MF25B11\x01'
    offset=8
    for begin,end,degree,fixed,num in [(-1,0,10,1,36),(1,0,10,1,81),
                                        (0,1,21,1,48),(0,1,21,-1,17)]:
        count,=struct.unpack_from('<H',data,offset);offset+=2
        assert count==num
        previous=Fraction(begin)
        for i in range(count):
            l,r,rad,i0,i1,*cf=RECORD.unpack_from(data,offset);offset+=RECORD.size
            assert all(map(math.isfinite,[l,r,rad,*cf])) and rad>0
            assert 0<=i0<i1<35
            l,r=Fraction(l),Fraction(r)
            assert previous==l and (r-l)*(end-begin)>0
            previous=r
            mid=(l+r)/2;step=(r-l)/2
            assert Fraction(float(mid))==mid and Fraction(float(step))==step
            y=[0.]*33;dy=[0.]*33;y[32]=1.;y[31-degree]=float(fixed)
            y[degree]=float(mid);dy[degree]=float(step)
            active=[k for k in range(35) if k not in (i0,i1)]
            verified=f((ctypes.c_double*105)(*cf),(ctypes.c_int*33)(*active),
                       (ctypes.c_double*33)(*y),(ctypes.c_double*33)(*dy),rad)
            assert verified==1,(degree,fixed,l,r)
        assert previous==end
        print(f'w=11: variable degree {degree}, fixed coefficient {fixed}, [{min(begin,end)},{max(begin,end)}], {count} whole intervals')
    assert offset==len(data)
    del f
    # Windows keeps a loaded DLL locked until FreeLibrary.
    if os.name=='nt':
        import _ctypes
        _ctypes.FreeLibrary(native._handle)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--clang',default=os.environ.get('CLANG') or shutil.which('clang'))
    args=ap.parse_args()
    if not args.clang:
        # Use the already-installed Lean toolchain on this research workstation.
        lean_clang=Path('E:/open-math-lab/MatrixFormal/.tools/lean-4.24.0-windows/bin/clang.exe')
        if lean_clang.is_file():args.clang=str(lean_clang)
        else:ap.error('Provide --clang PATH to a Clang supporting _BitInt(256).')
    with tempfile.TemporaryDirectory(prefix='mf25-w11-') as tmp:
        replay_lib(compile_kernel(tmp,args.clang))


if __name__=='__main__':
    main()
