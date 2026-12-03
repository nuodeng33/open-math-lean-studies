"""Singular-prefix weak axis: solve the three leading columns when a normalized shift is exceptional."""
from quartic_zero_quintic import native_support, prove_weight, model
from flint import fmpq_mpoly_ctx


def support():
    _,rows=native_support()
    supp=[{tuple(map(int,m[:5]))+(0,) for m in f.to_dict()} for f in rows]
    H,P,R,G,J=[tuple(int(i==j) for i in range(6)) for j in range(5)]
    def add(*v):return tuple(map(sum,zip(*v)))
    def sub(v,w):return tuple(a-b for a,b in zip(v,w))
    def weak(v,w):return (sub(v,w),False)
    def strong(v,w):return (sub(v,w),True)
    def check(n,b,allowed,c):
        for mon in supp[n]-set(allowed):prove_weight(tuple(c),sub(mon,b))
    p2=add(P,P);r2=add(R,R);r3=add(r2,R);prr=add(P,r2);gp=add(G,P);pr=add(P,R);hr=add(H,R)
    base=[strong(H,P),(P,True),(R,True),(J,True),weak(G,R),strong(p2,G)]
    for lo,hi in ((p2,prr),(prr,p2)):
        check(2,J,[J],base+[weak(hi,lo),strong(lo,J)])
        for rank,other in ((r3,pr),(pr,r3)):
            check(1,rank,[r3,pr],base+[weak(hi,lo),weak(J,lo),weak(other,rank)])
    base+=[strong(r2,P),weak(J,p2)]
    large=[r3,gp,hr]
    for ref in large:
        cone=base+[weak(head,ref) for head in large if head!=ref]
        for n in (0,1,3):check(n,ref,large+[pr],cone)

    # A bounded-deficiency head can have y much stronger than s^3/q.
    # First prove a cutoff without the q-based bound on the constant.
    # Here B has positive valuation and g dominates r as well as p.
    actual=[{tuple(map(int,m[:6])) for m in f.to_dict()} for f in rows]
    B=tuple(int(i==5) for i in range(6))
    def test(n,ref,keep,co):
        for term in actual[n]-set(keep):prove_weight(tuple(co),sub(term,ref))
    base=[strong(H,P),(P,True),(R,True),(J,True),(B,True),(add(H,G,G),True)]
    bounds=[p2,prr,add(H,G,G)]
    test(2,J,[J],base+[strong(k,J) for k in bounds])
    base+=[strong(P,G),strong(R,G)]
    for k in bounds:
        co=base+[weak(J,k)]+[weak(v,k) for v in bounds if v!=k]
        for ref,other in ((gp,add(G,r2)),(add(G,r2),gp)):
            test(0,ref,[gp,add(G,r2)],co+[weak(other,ref)])
    base+=[weak(P,r2),weak(r2,P)]
    for k in (p2,add(H,G,G)):
        co=base+[weak(J,k),weak((p2 if k!=p2 else add(H,G,G)),k)]
        test(3,gp,[gp,add(G,r2),add(R,G,J)],co)
    test(5,add(G,J),[add(G,J)],base+[weak(J,R),weak(R,J)])

    # B=0, D8 and the other fixed high slots all integral. Use p=theta
    # as a size bound, absorbing bounded D8 into its coefficients.
    # The free coefficient J11 is combined as its native 2*q*h*theta.
    co=[(P,True),(R,True),(J,True),weak(H,P),weak(P,H),(B,True),
        (add(H,G,G),True)]
    test(2,J,[J],co+[strong(v,J) for v in (p2,prr,add(H,G,G))])
    # For a pole in g, theta*g² and j must agree, so the mixed quadratic
    # term in R11 is alone. Direct comparison uses D8 possibly nonunit.
    cp=co+[(tuple(-v for v in G),True)]
    for low,other in ((J,add(H,G,G)),(add(H,G,G),J)):
        test(2,low,[J,add(H,G,G)],cp+[weak(other,low)])
    test(5,add(G,J),[add(G,J)],cp+[weak(J,add(H,G,G)),weak(add(H,G,G),J)])
    # Otherwise the ninth row forces j=O(theta). In the eleventh the only
    # pure theta terms are the native second quotient already evaluated.
    cg=co+[(G,False),(J,True)]
    test(2,J,[J],cg+[strong(H,J)])
    test(5,H,[H,P,add(G,J)],cg+[weak(J,H)])
    # This forces g a unit. A stronger r² would leave only -3g r².
    c0=co+[(G,False),(tuple(-v for v in G),False),weak(J,H)]
    test(0,r2,[add(G,r2)],c0+[strong(H,r2)])
    test(1,H,[add(H,G)],c0+[weak(r2,H)])


def main():
    support()
    R,raw=model()
    C=fmpq_mpoly_ctx.get(('P','Q','a','b'))
    P,Q,a,b=C.gens();zero=C.constant(0)
    A=2*P+a;B=2*Q+b;k=P-3*a/2;l=Q-3*b/2
    H=56*P*Q-30*a*b;chi=-15*a*b/2+P*B+Q*A-2*P*Q
    args=[zero]*5+[A,B,8*P,8*Q,H,A,B,chi]
    def term(i,e):
        f=R.from_dict({(0,)*5+m[5:]:v for m,v in raw[i].to_dict().items() if m[:5]==e})
        return f.compose(*args,ctx=C)
    # Original model uses (z,p,r,g,j) in its first five slots.
    coef=[term(i,(0,1,0,1,0)) for i in (0,1,3)]
    assert coef[:2]==[-4,0] and coef[2]-l*coef[0]-k*coef[1]==-16*b
    print('The new third column has Lambda coefficient -16b; its highest order cannot coexist with the two opposite deficiency directions.')


if __name__=='__main__':main()
