"""Generate the ordered supports and primary/fine lifts for recursive mixed-volume checks."""
from even_axis_native import build
from random import Random


def supports(recenter=False):
    R,F=build(None)
    x=list(R.gens())
    x[11]=F[6].subs({11:0})
    x[7]=F[7].compose(*x).subs({7:0})/2
    cols=[i for i in range(12) if i not in (7,11)]
    # Delay the densest equations; each extra origin bounds affine lengths.
    fs=[f.compose(*x) for f in F]
    if recenter:
        from flint import fmpq
        v,c,b,a,t,e,l2,l1,l0,s,k,z=R.gens()
        fs[11]=fs[11]-5*fs[10]/2-(fmpq(5,2)+e/8)*fs[8]
        y=list(R.gens())
        y[9]=2*s-2*a+fmpq(3,4)
        y[6]=l2+(8*a*e+32*a+e-12)/32
        fs=[f.compose(*y) for f in fs]
    out=[]
    for j in (9,8,10,11,0,1,2,3,4,5):
        points={tuple(int(k[i]) for i in cols) for k in fs[j].to_dict()}
        points.add((0,)*10)
        out.append(sorted(points))
    return out


def stage(ss,k,seed=125912):
    n=len(ss)
    basis=[(0,)*n]+[tuple(int(j==i) for j in range(n)) for i in range(n)]
    d=max(map(sum,ss[k]))
    shell=[tuple(d*v for v in s) for s in basis]
    augmented=ss[:k]+[ss[k]+sorted(set(shell)-set(ss[k]))]+[basis]*(n-k-1)
    idx=len(ss[k])
    primary=[[int(i==k and j>=idx) for j in range(len(s))] for i,s in enumerate(augmented)]
    rnd=Random(seed+k)
    fine=[[rnd.randrange(1,1000001) for _ in s] for s in augmented]
    return augmented,primary,fine,d


def verify_file(path,ss,seed=125912):
    import gzip
    import numpy as np
    from flint import fmpz_mat
    import csv
    upper=1
    checksum=0
    with gzip.open(path,"rt",encoding="ascii") as handle:
        records=csv.reader(handle)
        for k in range(len(ss)):
            T,H,S,degree=stage(ss,k,seed)
            S=[[r//8 for r in row] for row in S]
            A=[np.array(t,dtype=np.int64) for t in T]
            HP=[np.array(h,dtype=np.int64) for h in H]
            HF=[np.array(h,dtype=np.int64) for h in S]
            seen=set()
            outer=inner=0
            row=next(records);assert list(map(int,row))==[-1,k]
            n=int(next(records)[0])
            for _ in range(n):
                row=tuple(map(int,next(records)))
                vol=row[0]
                edges=list(zip(row[1::2],row[2::2]))
                assert len(edges)==len(T) and vol>0
                key=tuple(tuple(sorted(e)) for e in edges)
                assert key not in seen
                seen.add(key)
                vals=[];rhs=[]
                for a,h,f,(i,j) in zip(A,HP,HF,edges):
                    assert 0<=i<len(a) and 0<=j<len(a) and i!=j
                    vals.append((a[i]-a[j]).tolist())
                    rhs.append([int(h[j]-h[i]),int(f[j]-f[i])])
                mat=fmpz_mat(vals)
                assert abs(mat.det())==vol
                sol=mat.solve(fmpz_mat(rhs))*vol
                assert all(p.denominator==1 for p in sol.entries())
                assert max(abs(int(x)) for x in sol.entries())<2**55
                normals=np.array([[int(sol[i,j]) for j in range(2)] for i in range(len(T))],dtype=np.int64)
                assert int(abs(normals).max())*80+vol*200000<2**62
                base=np.all(normals[:,0]==0)
                for a,h,f,(i,j) in zip(A,HP,HF,edges):
                    primary=a@normals[:,0]+vol*h
                    fine=a@normals[:,1]+vol*f
                    tied=primary==primary[i]
                    assert primary[i]==primary[j]==primary.min()
                    assert fine[j]==fine[i]==fine[tied].min()
                    assert np.count_nonzero(tied & (fine==fine[i]))==2
                if base:
                    assert max(edges[k])<len(ss[k])
                    inner+=vol
                else:outer+=vol
            assert inner+outer==degree*upper,(k,inner,outer,upper)
            upper=inner
            checksum+=n
            print(k+1,n,inner,outer)
        assert not list(records)
    print("Checked",checksum,"cells, final mixed volume",upper)
    return upper


if __name__=="__main__":
    from pathlib import Path
    assert verify_file(Path(__file__).with_name("even-axis-mixed-cells.csv.gz"),supports())==13654
    assert verify_file(Path(__file__).with_name("even-axis-mixed-shift.csv.gz"),supports(True),seed=841923)==13411
