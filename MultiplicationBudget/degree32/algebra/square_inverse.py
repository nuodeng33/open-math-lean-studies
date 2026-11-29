"""Exact partial inverse for the 12x12, 8x24 degree-32 real chart.

All arrays are ordinary coefficients in ascending order. The normal form is
p=C(D²-U²+V)+beta D+R, with W=span{1,x,x²,x⁴,C} and U,V,R in W.
The reconstruction uses six coefficients of C as the only free unknowns.
"""
from fractions import Fraction as Q
from math import isqrt

def pad(a,n): return list(a)+[Q(0)]*max(n-len(a),0)
def add(a,b):
    n=max(len(a),len(b));return [x+y for x,y in zip(pad(a,n),pad(b,n))]
def scale(k,a):return [k*x for x in a]
def sub(a,b):return add(a,scale(-1,b))
def mul(a,b):
    p=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p
def divide(p,g):
    assert g[-1]==1
    r=list(p);q=[Q(0)]*max(0,len(p)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i]=r[i+len(g)-1]
        for j,x in enumerate(g):r[i+j]-=q[i]*x
    return q,r[:len(g)-1]
def vector(n,entries):
    a=[Q(0)]*(n+1)
    for j,v in entries.items():a[j]=Q(v)
    return a
def prefix_obstruction(c,d):
    return d[7]-(c[3]+c[6]*d[9]+c[5]*d[10]-2*c[6]*c[5])
def prefix_guard(c,d):
    return c[3]+2*d[10]*d[9]-3*c[6]*d[9]-3*c[5]*d[10]+4*c[6]*c[5]
def high(c,p):
    v,rem=divide(p,c)
    assert len(v)==25 and v[24]==1
    d=vector(12,{12:1})
    for j in range(11,4,-1):
        d[j]=(v[12+j]-mul(d,d)[12+j])/2
    return d,v,rem
def recover(p,octet):
    """Return six necessary and sufficient residuals on the indicated open stratum.

    Sign K>0 and nonzero guards are separate conditions, never removed by
    squaring. The result includes a reconstruction outside the residual-zero
    locus so that a symbolic or interval solver can evaluate the six functions.
    """
    p=list(map(Q,p));assert len(p)==33 and p[32]==1 and p[31]==0
    assert len(octet)==6
    c=vector(8,dict(zip([6,5,4,2,1,0],octet)));c[8]=Q(1)
    d,v,r=high(c,p); delta=prefix_obstruction(c,d)
    c[3]=Q(2,3)*delta
    d,v,r=high(c,p);assert prefix_obstruction(c,d)==0
    guard=prefix_guard(c,d)
    if not guard:raise ValueError("degenerate prefix guard")
    cc=mul(c,c);A=sub(mul(d,d),v)
    def inter(K,L0):
        L=[Q(0)]*5
        L[4]=(K-A[16])/2
        L[3]=-A[15]/2
        L[2]=K*c[6]-A[14]/2-d[10]*L[4]
        L[1]=K*c[5]-A[13]/2-d[10]*L[3]-d[9]*L[4]
        L[0]=L0
        D=add(d,L)
        E=sub(sub(mul(D,D),v),scale(K,cc))
        u=vector(4,{4:E[12]})
        u[2]=E[10]-c[6]*u[4]
        u[1]=E[9]-c[5]*u[4]
        return D,u,sub(E,mul(c,u))
    _,_,e0=inter(Q(0),Q(0))
    _,_,e1=inter(Q(1),Q(0))
    assert e1[11]-e0[11]==-guard
    K=e0[11]/guard
    if not K:raise ValueError("zero squared leading coefficient")
    D,_,_=inter(K,Q(0));_,s=divide(D,c)
    assert s[7]==0
    # Choose one nonzero relation for beta. Directions with s6=0 can use
    # the 5th or 3rd coefficient but are omitted from this single chart.
    if not s[6]:raise ValueError("sixth remainder coefficient zero")
    beta=r[6]/s[6]
    constraints=[r[7],r[5]-beta*s[5],r[3]-beta*s[3]]
    def low(l0):
        D,u,E=inter(K,l0);dm,_=divide(D,c)
        E=add(sub(E,scale(1/(4*K),mul(u,u))),scale(beta,dm))
        assert not any(E[9:])
        return [E[7],E[6]-c[6]*E[8],E[5]-c[5]*E[8],E[3]-c[3]*E[8]]
    lo,mid,hi=(low(Q(vv)) for vv in (-1,0,1))
    assert lo[0]==mid[0]==hi[0]
    constraints.append(mid[0])
    polys=[((hi[j]+lo[j])/2-mid[j],(hi[j]-lo[j])/2,mid[j]) for j in (1,2,3)]
    (a,b,cc0),(e,f,g),_=polys
    lin=e*b-a*f
    if not lin:raise ValueError("pair of quadratics has degenerate subresultant")
    l0=(a*g-e*cc0)/lin
    vals=[a*l0*l0+b*l0+c0 for a,b,c0 in polys]
    constraints.extend([vals[0],vals[2]])
    assert e*vals[0]-a*vals[1]==0
    if not a:raise ValueError("first quadratic is linear; use another chart")
    D,u,_=inter(K,l0)
    return constraints,dict(C=c,D=D,K=K,u=u,beta=beta)

def check_prefix(c,d):
    """Construct factors producing the degree-12 pivot from the octic modulo W."""
    u,v,w=c[6],c[5],c[3];s=d[10]-u;t=d[9]-v
    H=vector(8,{8:1,6:u,5:v,3:w}); g=d[8]
    z6=d[6]-g*u;z5=d[5]-g*v;z3=d[3]-g*w
    guard=prefix_guard(c,d)
    A4=(z6*t+z5*s-v*t*t+u*u*s*t-w*s*s+u*v*s*s-u*s*w-z3)/guard
    A2=z6-v*t+u*u*s-A4*(s-u)
    A1=z5-w*s+u*v*s-A4*(t-v)
    z=mul(add(H,vector(4,{4:A4,2:A2,1:A1})),vector(4,{4:1,2:s,1:t}))
    r=sub(d,z);r=sub(r,scale(r[8],H))
    assert all(not x or i in (0,1,2,4) for i,x in enumerate(r))

if __name__=='__main__':
    c=vector(8,{8:1,6:2,5:-1,4:3,3:2,2:1,1:-2,0:1})
    d=vector(12,{12:1,10:1,9:3,8:2,6:-3,5:2,4:1,3:2,2:4,1:-3,0:2})
    d[7]-=prefix_obstruction(c,d)
    def W(i4,i2,i1,i0,lead):
        return add(scale(lead,c),vector(4,{4:i4,2:i2,1:i1,0:i0}))
    U=W(2,4,-3,0,3);V=W(3,-1,5,2,4);R=W(7,6,-2,1,-2);b=Q(5)
    p=add(mul(c,add(sub(mul(d,d),mul(U,U)),V)),add(scale(b,d),R))
    checks,rep=recover(p,[c[j] for j in (6,5,4,2,1,0)])
    check_prefix(rep['C'],rep['D'])
    assert checks==[0]*6 and rep['K']==9 and rep['C']==c and rep['D']==d and rep['beta']==b
    print("Six exact residuals vanish; recovered original C,D, K=9, beta=5 and the normalized degree-12 prefix.")
