"""Both affine and infinite low-shift charts for V=0 and Q a unit at b=infinity."""
from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx
from balanced_unit_sigma_axes import axes


P=8101


def corner():
    _,e,h,rows,mixed,_=axes(None)
    rational=fmpq_mpoly_ctx.get(("S","Q","T","k","d","z"))
    S,Q,T,k,d,z=rational.gens()
    U=(30*S+5-10*T)/8-k*z
    finite=nmod_mpoly_ctx.get(("a","x"),P)
    chart=nmod_mpoly_ctx.get(("d","z"),P)
    def mod(c):return int(c.numerator)*pow(int(c.denominator),-1,P)%P
    def weight(m):return m[0]+sum(m[2:5])+2*m[5]+m[6]
    def compact(f):
        D=f.to_dict()
        top=max(map(weight,D))
        groups={}
        for m,c in D.items():
            key=(m[3],m[0],top-weight(m),3-m[5]-m[6],m[5],0)
            assert min(key)>=0
            groups.setdefault(m[4],{})[key]=c
        F=sum((rational.from_dict(v)*U**i for i,v in groups.items()),rational.constant(0))
        order=min(j[3] for j in F.to_dict())
        F=F//k**order
        return F.subs({2:0,3:0})
    forms=[compact(g) for g in rows+[mixed]]
    def card(f):
        return int(next(iter(f.to_dict().values()),0))
    def af(f,sv,qv):
        D=f.to_dict()
        uv=(30*sv+5)*pow(8,-1,P)%P
        m=max(map(weight,D))
        vals={}
        for e,c in D.items():
            if weight(e)!=m:continue
            key=e[5],e[6]
            vals[key]=(vals.get(key,0)+mod(c)*pow(qv,e[0],P)*pow(sv,e[3],P)*pow(uv,e[4],P))%P
        return finite.from_dict(vals)
    def inf(F,sv,qv):
        vals={}
        for m,c in F.to_dict().items():
            key=m[4],m[5]
            vals[key]=(vals.get(key,0)+mod(c)*pow(qv,m[1],P)*pow(sv,m[0],P))%P
        return chart.from_dict(vals)
    outcomes=[]
    for sv in (3917,4184):
        assert (20*sv**2-1)%P==0
        qvs=[v for v in range(P) if (4*v**2-3*sv**2-sv)%P==0]
        assert len(qvs)==2 and all(qvs)
        for qv in qvs:
            native=[af(f,sv,qv) for f in rows]
            assert native[1].derivative(0).degrees()==(0,0)
            polys=[native[1].resultant(native[i],0) for i in (0,2,3,4)]
            common=polys[0]
            for g in polys[1:]:common=common.gcd(g)
            assert common==1
            # The fifth row forces d=0 in the reciprocal chart.
            r10,r9,r7,r6,r5,r3,L=[inf(g,sv,qv) for g in forms]
            assert set(r5.to_dict())=={(3,0)}
            row=r10.subs({0:0})
            assert row.degrees()==(0,1)
            root=-card(row.subs({1:0}))*pow(card(row.derivative(1)),-1,P)%P
            obstruction=card(L.subs({0:0,1:root}))
            assert obstruction
            outcomes.append((sv,qv,root,obstruction))
    print("V=0, Q unit: finite resultants have gcd 1, reciprocal obstructions",outcomes)


if __name__=="__main__":
    corner()
