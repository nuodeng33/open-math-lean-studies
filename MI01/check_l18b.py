"""L18b. Strict remainders on all closed faces with 0<t<1.
Run python3 -BI check_l18b.py next to the two pinned scripts.
"""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from hashlib import sha256
from itertools import product
if not __debug__:
    raise RuntimeError("enable assertions")

def module(name,digest):
    path=Path(__file__).with_name(name+'.py')
    assert sha256(path.read_bytes()).hexdigest()==digest
    spec=spec_from_file_location(name,path)
    M=module_from_spec(spec)
    spec.loader.exec_module(M)
    return M
a=module("check_l18a","bd81df1fdd8a7e5ab39a64868067438d36f8aae48a2baafc2bb502b86ec0174b")
b=module("check_r09","64cb4967b34a54ba105512e21c4d9ffe9209c9e4dff9f5b921f2d8a90913711b")
np=a.np
def faces(tensor,paths,index=None):
    # S0: index 0,1,2.  Otherwise all closed faces; for B0 omit X=0.
    axes=(2,1,0)
    for path in paths:
        A=tensor
        for d,c in enumerate(path):
            A=a.splits(A,axes[d%3],c=='1')
        assert np.min(A)>=0
        for face in product((0,1,2),repeat=3): # 0 lower endpoint, 1 upper, 2 open
            if index in (0,1,2):
                coord=range(3 if index==1 else 2)
                if any(face[j]==0 and '1' not in path[axes.index(j)::3] for j in coord):
                    continue # t=0
                if all(face[j]==1 and '0' not in path[axes.index(j)::3] for j in coord):
                    continue # t=1
            if index=='B0' and face[0]==0:
                assert path==''
                continue
            assert np.max(A[tuple((0,-1,slice(None))[k] for k in face)])>0,(path,index,face)

def S0():
    h=a.build(a.X,a.Y,a.qrat('1.08'),a.qrat('5/8'))
    Q=a.bw(a.shape(h[:1],0))
    faces(Q,[''],0)
    for i in range(3):
        M=a.bw(a.shape(h[1:],i))
        if i!=1: assert M.shape[2]==11
        faces(M,['000','001','010','0110','0111','10','11'] if i==1 else [''],i)
    print('S0 strict PASS',flush=True)
def strict_charts(h,lo,hi,mlo,mhi,sign,paths=None):
    assert len(h)==12 and h[1] and h[-1]
    P=a.raw(h[1:])*sign
    for ax,l,u in [(0,lo,hi),(1,mlo,mhi)]:
        P=a.power(P,a.F(l),a.F(u),ax)
    faces(P,paths if paths is not None else [''],'B0' if a.F(lo)==0 else None)
def R09():
    def check(A,path):
        assert A.min()>=-2**60
        for i in ((0,-1) if '1' in path[::2] else (-1,)):
            for j in ((0,-1) if '1' in path[1::2] else (-1,)):
                assert b.pos(A[i,j,:].reshape(1,1,-1)-1),(path,i,j)
    def tree(A,paths,prefix=''):
        if prefix in paths:
            if paths[prefix]=='F':check(A[-1],prefix)
            if paths[prefix]=='Z':check(A[-2],prefix)
            if paths[prefix]=='pair':
                check(A[-1],prefix)
                check(A[-2],prefix)
            return
        for j,child in enumerate(zip(*(b.split(v,len(prefix)%2) for v in A))):
            tree(child,paths,prefix+str(j))
    for Z in (False,True):
        nodes=b.cases(Z)
        assert all(p[0] and p[-1] and len(p)==(5 if Z else 11) for p in (b.buildZ() if Z else b.buildF())[2:])
        paths={p:n for n,p in b.go(nodes,Z)}
        assert '!' not in paths.values() and len(paths)==(263 if Z else 29)
        tree(nodes,paths)
        print("Z" if Z else "F",len(paths),"strict PASS",flush=True)

if __name__=='__main__':
    S0()
    # Same polynomial charts; only replace the final sign checker in memory.
    a.charts=strict_charts
    a.short()
    a.outer()
    # The M0,M1,M2 chart checks already require every coefficient strictly positive.
    R09()
    print("L18b strict PASS")
