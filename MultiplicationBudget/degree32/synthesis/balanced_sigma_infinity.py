"""Weighted resultant faces at b=infinity and the ordinary unit high chart."""
from flint import nmod_mpoly_ctx, nmod_poly

from balanced_sigma_order import weighted_norm
from balanced_unit_sigma_axes import axes


P=8101


def reduce(c):
    return int(c.numerator)*pow(int(c.denominator),-1,P)%P


def faces():
    ordinary=weighted_norm(3,"b_pole",1)
    assert ordinary.degrees()[4]==1248
    assert reduce(ordinary.to_dict()[(0,0,0,0,0)])==1396
    initials=[]
    for row,degree,expected in [(0,10,[7879,5151,6230]),(3,12,[1602,4536,1139])]:
        f=weighted_norm(row,"edge",degree+1)
        data=f.to_dict()
        assert {k[3] for k in data}=={degree}
        eq=nmod_poly([reduce(data.get((0,0,0,degree,j),0)) for j in range(f.degrees()[4]+1)],P)
        assert eq==nmod_poly(expected,P)
        initials.append(eq)
    assert initials[0].gcd(initials[1])==1
    print("At b=infinity both inequalities v(u)<v(b), v(u)>v(b) are excluded.")


def ordinary_source():
    _,e,h,rows,mixed,cross=axes(None)
    ring=nmod_mpoly_ctx.get(("a","x","s","u","q"),P)
    def head(g):
        def degree(k):
            return k[0]+sum(k[2:5])+2*k[5]+k[6]
        top=max(map(degree,g.to_dict()))
        return ring.from_dict({(k[5],k[6],k[3],k[4],k[0]):reduce(c)
                               for k,c in g.to_dict().items() if degree(k)==top})
    equations=list(map(head,[e,h]+rows+[mixed,cross]))
    a,x,s,u,q=ring.gens()
    v=(30*s+5)*pow(8,-1,P)-u
    e,h=equations[:2]
    q_zero=e.subs({4:0}).resultant(h,2)
    normalized=lambda f:f/f.leading_coefficient()
    assert normalized(q_zero)==(u+4570)*(u**3+3524*u**2+58*u+1266)*(u+1012)**2
    hv=h.resultant(v,3)
    ev=e.resultant(v,3)
    assert normalized(hv)==s*(s+3917)*(s+4184)
    assert normalized(hv.resultant(ev,2))==q**2*(q+388)*(q+3495)*(q+4606)*(q+7713)
    data="w,a,x,s,u,q\n8101\n"+",\n".join(str(f).replace(" ","") for f in equations)
    return (data+",\n30*w*s*u*q+5*w*u*q-8*w*u^2*q-1\n").encode("ascii")


if __name__=="__main__":
    import argparse
    import hashlib
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit",type=Path,metavar="INPUT")
    args=parser.parse_args()
    faces()
    data=ordinary_source()
    print("Finite-field input SHA-256",hashlib.sha256(data).hexdigest())
    if args.emit:args.emit.write_bytes(data)
