"""D10=1 and B,G small. Large shifts by exact QQ determinants.
The a slot denotes the normalized Y29 in the odd jet.
"""
from reflection_free_rows import section,rows,fmpq_mpoly_ctx
from flint import fmpq
from itertools import combinations
ring=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c','s','r'))
a,b,d,f,g,x,t,u,c,s,r=ring.gens()
Z0=ring.constant(0)
O=ring.constant(1)
Y=[Z0]*32+[O]
Y[29]=a
def jet(pp):
    return ring.from_dict({m:cc for m,cc in pp.to_dict().items() if m[0]+m[1]+m[4]+m[10]<=1})
T,V,W,L,P,h=section(Y,O,b,d,f,g,x)
D,C8,eqs=rows(Y,O,b,d,f,g,x,t,u,c,s,r)
A,B,k,l=V[6],V[5],W[2],W[1]
S7,S6,S5,S3,r11,r10,r9,r7,r6,r5,r3=eqs
J=L[3]-k*g-l*f
psi=jet(J+P[11]/2)
N=jet(V[4]*P[11]-P[7])
E=[jet(pp) for pp in eqs]
s7,s6,s5,s3,u11,u10,u9,u7,u6,u5,u3=E
u9-=A*u11
u7-=A*u9+jet(B)*u10+jet(V[4])*u11
u3-=k*u5+jet(l)*u6
S3=s3-k*s5-jet(l)*s6
cut={9:0,10:0,5:0}
Ceq=[N,u6.derivative(8),u5.derivative(8),u3.derivative(8)]
Ceq=[pp.subs(cut) for pp in Ceq]
def plug(pp,val):
    return pp.compose(a,b,d,f,g,x,t,val*O,c,s,r)
L0=c
beta=x
def modc(uu,ss):
    ss2=ss+uu.derivative(8)
    p0=ss2.subs(cut)
    assert plug(p0,0)+2*t*p0.derivative(7)==0
    return (uu.subs({**cut,8:0})+x*plug(ss2.derivative(5).subs(cut),0)
        +2*t*x*ss2.derivative(5).subs(cut).derivative(7)+L0*p0.derivative(7)
        -ss2.derivative(9).subs(cut)*u10.subs({**cut,8:0})/2-ss2.derivative(10).subs(cut)*u9.subs({**cut,8:0})/2)
L=Ceq[:4]+[u11.subs({**cut,8:0})-x*jet(h),u7.subs({**cut,8:0})+x*psi,modc(u6,s6),modc(u5,s5),modc(u3,S3)]
def frac(pp,k0,vv,den):
    m0=pp.degrees()[k0]
    if m0<1:return pp
    return sum((ring.from_dict({mm[:k0]+(0,)+mm[k0+1:]:kk})*vv**mm[k0]*den**(m0-mm[k0]) for mm,kk in pp.to_dict().items()),Z0)
def norm(pp):
    if not pp:return pp
    while not pp%f:pp=pp//f
    return pp
def elim(L1,ij,k0):
    num=-L1[ij].subs({k0:0})
    dd=L1[ij].derivative(k0)
    assert num+L1[ij]==dd*ring.gen(k0)
    assert dd.degrees()[3]==dd.total_degree() and len(dd)==1
    return [norm(frac(pp,k0,num,dd)) for pp in L1]
B1=elim(elim(L,1,6),6,8)
def mat(rows):
    return [[pp.derivative(ii) for ii in (0,1,4)] for pp in rows]
def det(a1,b1,c1):
    p0,p1,p2=a1
    q0,q1,q2=b1
    r0,r1,r2=c1
    return p0*(q1*r2-q2*r1)+p1*(q2*r0-q0*r2)+p2*(q0*r1-q1*r0)
mm=mat(B1)
D0=det(mm[0],mm[2],mm[3])
M1=[norm(det(mm[i0],mm[j0],mm[k0])) for i0,j0 in combinations([0,2,3],2) for k0 in (4,5,7,8)]
cutR={0:0,1:0,4:0,5:0,9:0}
even=[eqs[i].subs(cutR) for i in (5,8)]
Q=[eqs[i].subs(cutR)//r for i in (6,7,9,10)]
Q.append(even[1]-even[0]*even[1].derivative(10).derivative(10)/2)
R=elim(Q,0,8)
S0=elim(R,1,6)

def check():
    assert psi==5*(9*a*d-7*a-24*b*d+20*b)
    assert jet(h)==-5*(3*a-8*b)
    assert N==-(135*a*d**2-210*a*d-15*a-360*b*d**2+600*b*d+36*b+2*f*g)/3
    assert psi.derivative(0)*N.derivative(1)-psi.derivative(1)*N.derivative(0)==-20*(15*d**2-3*d+4)
    assert (4*psi**2-9*N*jet(h)).subs({0:1,1:fmpq(1,3),4:0})==5*(45*d**2-30*d+47)/9
    lam1=[pp.compose(5-6*d-3*x,(3*(5-6*d-3*x)-1)/8,d,Z0,Z0,x,t,u,c,s,r) for pp in [psi,N]]
    assert lam1==[-15*x/2,(30*d*d+30*d*x-6*d-3*x+8)/2]
    # H=psi=0 forces a=b=f=0 and g nonzero in the polar c case.
    cc0={0:0,1:0,3:0,4:1}
    assert L[1].subs(cc0).gcd(L[3].subs(cc0))==1
    assert even[0].derivative(10)==2*r
    assert all(not row.derivative(10) for row in Q)
    assert norm(S0[2].resultant(S0[3],2).gcd(S0[2].resultant(S0[4],2)))==1
    assert all(not pp%r for pp in (eqs[i].subs(cutR) for i in (6,7,9,10)))
    # Verify elimination directly for f=0, without cancelling powers of f.
    assert Q[0].derivative(8)==2
    cp=-Q[0].subs({8:0})/2
    cp0=[pp.compose(a,b,d,Z0,g,x,t,u,cp.subs({3:0}),s,r) for pp in Q]
    assert cp0[1].gcd(cp0[2].resultant(cp0[3],6))==1
    assert R[1].subs({3:0}).gcd(R[2].subs({3:0}).resultant(R[3].subs({3:0}),6))==1
    print('Pure linear shift excluded, both F charts.')
    # Every nonzero row after the two even pivots is linear in the odd direction.
    for pp,coeff in zip(B1,mm):
        assert pp==sum((q0*j0 for q0,j0 in zip(coeff,(a,b,g))),Z0)
        assert all(ij in (2,3,5) or deg0<=0 for v0 in coeff for ij,deg0 in enumerate(v0.degrees()))
        assert pp.degrees()[5]<=1
    p0=norm(D0)
    result=[]
    for i0,j0 in [(0,1),(2,3),(4,5)]:
        pp=norm(M1[i0]*M1[j0].derivative(5)-M1[j0]*M1[i0].derivative(5))
        rho=norm(p0.resultant(pp,2))
        assert rho and rho.degrees()[3]==rho.total_degree()
        result.append(rho)
    assert [pp.total_degree() for pp in result]==[90,124,84]
    assert result[0].gcd(result[1]).gcd(result[2])==1
    lc=[pp.subs({3:0}) for pp in L]
    mt=mat(lc)
    pt=lc[1]
    D1=det(mt[0],mt[2],mt[3])
    d1,d2=[det(mt[0],mt[2],mt[i0]) for i0 in (4,5)]
    z0=d1.derivative(5)*d2-d1*d2.derivative(5)
    assert D1.resultant(z0,6).gcd(pt)==1
    print('Pole of c: F!=0 eliminants 90,124,84 have gcd 1. F=0 has a separate gcd 1.')

def finite_matrix():
    even=[E[ii] for ii in (1,5,8)]
    odd=[E[ii] for ii in (0,2,3,4,6,7,9,10)]
    vectors=[a,b,g,r]
    matrix=[[pp.derivative(ii) for ii in (0,1,4,10)] for pp in odd]
    for pp,cc in zip(odd,matrix):
        assert pp==sum((l0*v0 for l0,v0 in zip(cc,vectors)),Z0)
    assert all(not pp.derivative(ii) for pp in even for ii in (0,1,4,10))
    return even,matrix


def universal():
    C=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c','s','r')+tuple('y'+str(ii) for ii in range(31)))
    a,b,d,f,g,x,t,u,c,s,r,*labels=C.gens()
    Y=labels+[C.constant(0),C.constant(1)]
    T,V,W,L,P,h=section(Y,a,b,d,f,g,x)
    _,_,eqs=rows(Y,a,b,d,f,g,x,t,u,c,s,r)
    A,B,k,l=V[6],V[5],W[2],W[1]
    S7,S6,S5,S3,u11,u10,u9,u7,u6,u5,u3=eqs
    u9-=A*u11
    u7-=A*u9+B*u10+V[4]*u11
    u3-=k*u5+l*u6
    S3-=k*S5+l*S6
    assert [pp.derivative(8) for pp in [u11,u10,u9,u7]]==[-P[11],2*s,2*r,V[4]*P[11]-P[7]]
    for rr,ss,co in zip((u6,u5,u3),(S6,S5,S3),(f,g,L[3]-k*g-l*f)):
        slope=rr.derivative(8)
        assert not slope.derivative(8)
        assert (slope+ss).subs({9:0,10:0,5:0})==(u-2*t)*co.subs({5:0})
    print('The three c slopes cancel against S before specializing the target.')


if __name__=='__main__':
    universal()
    check()
    finite_matrix()
