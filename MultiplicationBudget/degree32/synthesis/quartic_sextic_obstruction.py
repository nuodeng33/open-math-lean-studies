"""Exact derivative, target-perturbation and circuit pullback at the sextic centre."""
from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx
from quartic_sextic_radius import division


def tangent():
    ring=fmpq_mpoly_ctx.get(('p','r','i','b','j'))
    p,r,i,b,j=ring.gens();zero=ring.constant(0);one=ring.constant(1)
    divisor={4:p,3:one,2:r,1:i,0:b}
    q,even=division([zero]*16+[one],divisor,6)
    source=[zero]*13
    for k,x in enumerate(q):source[k]+=j*x;source[k+2]+=x
    _,odd=division(source,divisor,6)
    rows=odd[1:6]+[even[3]]
    centre={0:0,1:0,2:0,3:fmpq(2,3),4:0}
    def at(h):return h.subs(centre).to_dict().get((0,)*5,fmpq(0))
    assert all(not at(h) for h in rows)
    jac=fmpq_mat([[at(h.derivative(a)) for a in range(5)] for h in rows])
    v=[19,0,12,0,48];slope=fmpq_mat([[x] for x in v])
    assert jac.rank()==4 and jac*slope==fmpq_mat(6,1)
    annihilator=fmpq_mat([[0,1,0,0,fmpq(1,3),-3]])
    assert annihilator*jac==fmpq_mat(1,5)
    assert all(jac[5,k]==0 for k in range(5))
    second=[sum((v[a]*v[b]*at(h.derivative(a).derivative(b))/2 for a in range(5) for b in range(5)),fmpq(0)) for h in rows]
    assert second==[0,418,0,0,1356,290]
    assert annihilator*fmpq_mat([[x] for x in second])==fmpq_mat(1,1)
    print('Rank 4; tangent (19,0,12,0,48); six quadratic coefficients:',second)


def perturbation():
    ring=fmpq_mpoly_ctx.get(('A','B','D10','D9','F','D3rel','Y30','Y29'))
    A,B,D10,D9,F,D3,Y30,Y29=ring.gens();zero=ring.constant(0);one=ring.constant(1)
    # Native multiplication modulo eps^4. The five odd equations are
    # divided by -eps*F, while the sixth equation is used unchanged.
    def jet(*x):return list(x)+[zero]*(4-len(x))
    def sub(a,b):return [x-y for x,y in zip(a,b)]
    def mul(a,b):return [sum((a[k]*b[i-k] for k in range(i+1)),zero) for i in range(4)]
    div={10:jet(0,0,D10),9:jet(0,0,0,D9),6:jet(1),5:jet(0,F),3:jet(0,0,0,D3),0:jet(2*one/3)}
    yy=[jet(0) for _ in range(33)];yy[32]=jet(1);yy[30]=jet(0,0,Y30);yy[29]=jet(0,0,0,Y29)
    for n in range(32,11,-1):
        for k,h in div.items():yy[n-12+k]=sub(yy[n-12+k],mul(yy[n],h))
    yy[6]=sub(yy[6],mul(yy[8],jet(0,0,A)))
    yy[5]=sub(yy[5],mul(yy[8],jet(0,0,0,B)))
    ob=-yy[5][3]-yy[11][3]/3-3*F*yy[6][2]
    res=15*A*F+5*B+90*D10*F+10*D9+132*F**3-35*F*Y30-20*D3-Y29
    assert -9*ob==res
    print('Native relative-order two obstruction:',res)


def prefix(slope, w_product, d3_product, low_slope):
    ring=fmpq_mpoly_ctx.get(('s','P','Q','u','v'))
    s,P,Q,u,v=ring.gens();zero=ring.constant(0);one=ring.constant(1)
    a,b=slope*u,slope*v;A=2*P+a;B=2*Q+b;k=P-3*a/2;l=Q-3*b/2
    W=w_product*u*v;chi=W/3+5*a*b/2+P*B+Q*A-2*P*Q
    C=[one,zero,A,B,s,chi,(A-k-2*u/3)*s,(B-l-2*v/3)*s,zero,zero]
    Y=[one,zero,8*P,8*Q,zero,W+56*P*Q]+[zero]*4
    ratio=[];root=[one]
    for n in range(10):
        ratio.append(Y[n]-sum((ratio[k]*C[n-k] for k in range(n)),zero))
        if n:root.append((ratio[n]-sum((root[k]*root[n-k] for k in range(1,n)),zero))/2)
    assert root[9].degrees()[0]<=1
    d3=root[9].derivative(0)+chi/2
    assert d3==P*v/3+Q*u/3+d3_product*u*v
    h=15*A*v*u*u+5*B*u**3+90*(A+k)*v*u*u+10*(B+l)*u**3+132*v**3-35*(8*P)*v*u*u-60*d3*u*u-8*Q*u**3
    assert 2*h==24*Q*u**3-low_slope*u**3*v+264*v**3
    print(f'Pulled back: 3*Y29 - {low_slope}*V + 264*(V/U)^3 = 0.')


if __name__=='__main__':
    tangent();perturbation()
    prefix(fmpq(5,12),fmpq(-29,24),fmpq(1,4),55)
    prefix(fmpq(1,4),fmpq(17,8),fmpq(5,12),65)
