"""Strong linear-shift bounds and special B=0 filtering at the half resonance."""
from flint import fmpq_mpoly_ctx
from quartic_zero_quintic import native_support, model, prove_weight


def raw_linear_bounds():
    _,rows=native_support(include_tenth=True)
    polys=[]
    for i,budget in [(0,6),(2,5),(5,4)]:
        bounds={}
        for powers in rows[i].to_dict():
            ht,p,r,y,z=powers[:5]
            assert sum(powers[10:13])<=p
            c=(budget-ht-p-2*(r+y+z))//3
            key=r,y,z,c
            bounds[key]=max(bounds.get(key,-1),p)
        polys.append(bounds)
    six,nine,eleven=polys
    assert {e for e in six if sum(e)==3}=={(3,0,0,0),(2,1,0,0)}
    assert nine=={(0,0,0,0):5,(1,0,0,0):3,(0,1,0,0):2,(0,0,1,0):3,(0,0,0,1):2,
                  (2,0,0,0):1,(1,0,1,0):1,(0,2,0,0):0,(0,1,1,0):0,(0,0,1,1):0}
    assert eleven=={(0,0,0,0):4,(1,0,0,0):2,(0,1,0,0):2,(0,0,1,0):2,
                    (0,0,0,1):1,(0,1,1,0):0}
    def block(row,idx):
        rc=rows[row].context()
        return rc.from_dict({(0,)*5+e[5:]:v for e,v in rows[row].to_dict().items()
                             if e[:5]==idx})
    assert block(2,(0,0,0,0,1))==2 and block(5,(0,0,0,1,1))==2
    assert block(6,(0,0,0,1,0))==2
    print("Native ninth and eleventh bounds; only r^3 and r^2 y occur in the cubic sixth slot.")


def orders():
    _,rows=native_support(include_tenth=True)
    supp=[{tuple(map(int,m[:6])) for m in f.to_dict()} for f in rows]
    H,P,R,G,J,B=[tuple(int(i==j) for i in range(6)) for j in range(6)]
    plus=lambda *xs:tuple(map(sum,zip(*xs)))
    dx=lambda x,y:tuple(i-j for i,j in zip(x,y))
    gt=lambda x,y:(dx(x,y),True)
    ge=lambda x,y:(dx(x,y),False)
    def check(n,ref,allowed,conds):
        for e in supp[n]:
            if e[:5] not in [f[:5] for f in allowed]:
                prove_weight(tuple(conds),dx(e,ref))
    p2=plus(P,P);r2=plus(R,R);r3=plus(R,R,R)
    pr=plus(P,R);pg=plus(P,G);rgj=plus(R,G,J);rrg=plus(R,R,G)
    prr=plus(P,R,R);hgg=plus(H,G,G);gj=plus(G,J)
    base=[gt(H,P),(P,True),(R,True),(J,True),(B,True),(hgg,True),gt(p2,G)]
    for k in (p2,prr,hgg):
        co=base+[ge(v,k) for v in (p2,prr,hgg) if v!=k]
        check(2,J,[J],co+[gt(k,J)])
        for ref in (pg,rrg):
            check(0,ref,[pg,rrg],co+[ge(J,k),gt(P,G),gt(R,G),
                                     ge((pg if ref==rrg else rrg),ref)])
    lo=base+[ge(r2,P),gt(P,G),gt(R,G)]
    for k in (p2,hgg):
        co=lo+[ge(J,k),ge((p2 if k==hgg else hgg),k)]
        for ref in (pg,rgj):
            check(3,ref,[pg,rrg,rgj],co+[ge((pg if ref==rgj else rgj),ref)])
    check(5,gj,[gj],lo+[ge(plus(R,J),P),ge(P,plus(R,J))])

    # When g is between p² and p but stronger than r, the third row is
    # needed if the actual eighth head is strictly weaker than the budget.
    co=base+[ge(G,P),gt(R,G),ge(J,p2)]
    for n in (0,3):
        check(n,pg,[pg],co)
    # The fifth slot fixes r²/p when g is at most r and the fifth head is a unit.
    for k in (p2,prr):
        co=base+[ge(G,R),ge((p2 if k==prr else prr),k),ge(J,k)]
        for ref in (r3,pr):
            check(1,ref,[r3,pr],co+[ge((r3 if ref==pr else pr),ref)])
    co=base+[ge(G,R),ge(P,r2),ge(r2,P),ge(J,p2)]
    for n in (0,1,3):
        check(n,pr,[pr,r3,pg,rrg],co)
    # Once the fifth-head ratio survives, g is at least r and r² is
    # comparable to p. The true tenth readout has exactly its 2g term.
    co=base+[ge(G,R),ge(R,G),ge(r2,P),ge(P,r2),gt(J,G)]
    check(6,G,[G],co)
    co=base+[gt(R,G),ge(r2,P),ge(P,r2),gt(J,G)]
    check(6,G,[G],co)
    # On the first (g >> r) residual angle, combine the ninth and
    # eleventh slots without losing qh when the radius is large.
    co=base+[ge(P,r2),ge(r2,P),gt(R,G),gt(R,J)]
    for stronger,weaker in [(p2,hgg),(hgg,p2)]:
        cone=co+[ge(weaker,stronger),ge(J,stronger)]
        check(2,stronger,[J,p2,prr,hgg],cone)
        # For slot 11 remove its complete original D0 column exactly.
        ref=plus(stronger,G)
        keep=[gj,plus(p2,G)]
        for m in rows[5].to_dict():
            ht,pv,ra,ga,ja=m[:5]
            d0=(4-ht-pv-2*(ra+ga+ja))//3
            if d0==0 and m[:5] not in [x[:5] for x in keep]:
                prove_weight(tuple(cone),dx(tuple(map(int,m[:6])),ref))
    print("Verified Newton supports for g dominant, r dominant and the missing-eighth-pivot branch.")


def leading_columns():
    R,rr=model()
    z,p,r,g,j,A,B,Y30,Y29,Y27,H6,H5,H3=R.gens()
    def coefficient(i,e):
        return R.from_dict({(0,)*5+m[5:]:v for m,v in rr[i].to_dict().items() if m[:5]==e})
    k,l=(Y30-3*A)/2,(Y29-3*B)/2
    def lam(e):
        return coefficient(3,e)-k*coefficient(1,e)-l*coefficient(0,e)
    assert lam((0,0,2,1,0))==0
    assert lam((0,1,0,1,0)).subs({6:0})==4*(Y29-H5)
    # In the reduced model H5 is the fifth head divided by D8. Removing
    # this formal denominator gives 4*(Y29*p0 - D5/M).
    assert coefficient(0,(0,1,0,1,0))==-4
    assert coefficient(0,(0,0,2,1,0))==-3
    assert coefficient(3,(0,1,1,1,1))==0
    assert coefficient(3,(0,0,1,1,1))==-4
    assert not any(e[3] for e in rr[1].to_dict())
    assert coefficient(1,(0,0,3,0,0)).subs({6:0})==-Y29
    assert coefficient(1,(0,1,1,0,0)).subs({6:0})==-6*H5
    print("B=0: the mixed pg column is 4*(Y29*p0 - D5/M); the r^2*g column vanishes.")


def split_linear_head():
    # Parameterize the true eight, six and three slots without dividing by
    # D8: zeta=(D5-B D8)/lambda^4 and D8/lambda^4=eta*zeta.
    from quartic_sextic_radius import division
    C=fmpq_mpoly_ctx.get(('w','r','c','l','j','eta','B'))
    w,r,c,l,j,eta,B=C.gens();p=eta*w;BB=B-2*l/3
    z,o=C.constant(0),C.constant(1)
    d={4:p,2:r,1:o,0:c}
    q,e=division([z]*16+[o],d,6)
    odd=[z]*15
    for k,h in enumerate(q):
        for n,v in [(4,BB+l),(2,p*BB+w),(0,l*r+j)]:
            odd[n+k]-=h*v
    odd[14]+=3*B
    _,odd=division(odd,d,6)
    odd[2]-=BB*e[4]
    rows=odd[1:6]+[e[3]]
    centre={i:0 for i in range(5)}
    assert [[f.derivative(k).subs(centre) for k in range(5)] for f in rows]==[
        [0,0,0,0,0],[-3,0,0,0,0],[0,0,2*B,0,0],[0,0,0,-1,0],[0,0,0,0,2],[0,0,0,0,0]]
    assert [f.derivative(1).derivative(1).subs(centre)/2 for f in rows]==[0,0,0,0,0,-3]
    assert e[3]==-p**4+6*p*p*r-4*p*c-3*r*r
    print("l=0 and D8=O(T5): third pivot -3 is independent of D8/T5.")


if __name__=="__main__":
    raw_linear_bounds()
    orders()
    leading_columns()
    split_linear_head()
