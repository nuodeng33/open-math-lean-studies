"""Five-dimensional support bounds for either true terminal observable on the 198-sheet curve."""
from pathlib import Path
from flint import fmpq
from even_axis_mixed import verify_file
from even_axis_trigonal import rows,cleared
from residue_upper import certified_hull


def supports(target):
    ring,_,f=rows()
    z,a,b,j,value=[ring.gen(k) for k in (9,3,2,10,11)]
    x=list(ring.gens())
    x[9]=z-2*a+fmpq(3,4)
    x[2]=b+a+fmpq(1,24)
    f=[p.compose(*x) for p in f]
    f[target]-=value
    gamma=f[1].derivative(10)
    assert gamma==-3*b
    head=-f[1].subs({9:0,0:0,10:0})
    f=[cleared(h,10,head+gamma*z*j,gamma) for h in f]
    for i,idx in ((1,0),(7,6),(8,8),(2,4)):
        d=f[i].derivative(idx)
        n=-f[i].subs({idx:0})
        common=d.gcd(n)
        d,n=d//common,n//common
        guard=d
        for q in (z,b):
            while not guard%q:
                guard//=q
        assert guard and guard.is_constant()
        f=[cleared(h,idx,n,d) for h in f]
        for ix,h in enumerate(f):
            for q in (z,b):
                while h and not h%q:
                    h//=q
            f[ix]=h
    xs=list(ring.gens())
    xs[5]+=16*z
    f=[f[i].compose(*xs) for i in (0,3,4,9,target)]
    assert not (f[2]-f[1])%z
    f[2]=(f[2]-f[1])//z
    for i,h in enumerate(f):
        while h and not h%b:
            h//=b
        f[i]=h
    return [sorted({tuple(int(m[j]) for j in (1,5,9,10,2)) for m in p.to_dict()}|{(0,)*5})
            for p in f]


def main():
    for row,expected in ((5,5163),(6,5348)):
        sets=supports(row)
        assert [len(s) for s in sets]==[276,444,351,32,679 if row==5 else 807]
        vertices=[sorted(certified_hull(s)[0]) for s in sets]
        archive=Path(__file__).with_name("even-axis-third-"+str(row)+"-cells.csv.gz")
        assert verify_file(archive,vertices,seed=45177)==expected
    print("On the 198-sheet curve the two rational functions have degrees at most 5163 and 5348.")


if __name__=="__main__":
    main()
