"""Extra E8 branch choices. Run with --mod to perform two-root controls."""
from inputs import read
from exact import exact
from fractions import Fraction as Q
from math import lcm
import sys
if not __debug__:raise SystemExit("Run without -O")

def finish():
    data=read()
    t=data["E8"]
    if "--mod" in sys.argv:
        from modular import calc,residue
        tc=dict(nclasses=len(t["sizes"]),class_sizes=t["sizes"],group_order=t["group_order"],
                rho_a=t["weights"],irr=t["characters"],inverse_class=[i+1 for i in t["inverse"]])
    def age(s):
        return sum(Q(j*a,len(s)) for j,a in enumerate(s))
    for b,c,n,maj,mi in [(5,28,11,5,2),(5,66,11,5,2),(66,90,7,6,1),
                          (66,66,8,7,1),(9,66,9,8,1),(9,9,10,9,1)]:
        x,y=[t["spectra"][u-1] for u in (b,c)]
        assert y[0]==0
        assert 8-x[0]+8-y[0]+n-16==maj+mi
        assert age(x)+age(y)+Q(n,2)-8==mi
        assert maj*mi==n-1
        degree,vol=exact(t,c,b,26,n)
        assert lcm(len(x),len(y),2) in [4,12]
        assert degree>0 and vol>0
        print("B",b,"C",c,"R",n,"signature",maj,mi,"degree",degree,"volume",vol,flush=True)
        if "--mod" in sys.argv:
            r1=calc(tc,c,[b],[26],n)
            r2=calc(tc,b,[c],[26],n)
            assert r1==r2==residue(vol)
            print("two roots and rational volume agree mod 65537:",r1,flush=True)

if __name__=="__main__":
    finish()
