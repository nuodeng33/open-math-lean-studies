"""Two weighted layers in the F=1 chart, with independent shifts.
Here w=Y29. The b,g,r variables are ratios to w. m,p,i,j,l are labels.
"""
from reflection_free_rows import rows,section,fmpq_mpoly_ctx
from itertools import combinations
from flint import fmpq
ctx=fmpq_mpoly_ctx.get(('a','b','d','s','g','x','t','u','c','r','y','n','m','p','q','w','i','j','k','l','m1','m2'))
a,b,d,s,g,x,t,u,c,r,y,n,m,p,q,w,i,j,k,l,m1,m2=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
Y=[Z]*32+[O];Y[29]=w; Y[30]=y; Y[27]=w*n; Y[28]=m; Y[25]=w*p; Y[26]=q
Y[24]=i;Y[23]=w*j;Y[22]=k;Y[21]=w*l;Y[20]=m1;Y[19]=w*m2
T,V,W,L,P,h=section(Y,a,b*w,d,O,g*w,x)
D,C8,eqs=rows(Y,a,b*w,d,O,g*w,x,t,u,c,s,r*w)
S7,S6,S5,S3,r11,r10,r9,r7,r6,r5,r3=eqs
A,B=C8[6],C8[5]
r9=r9-A*r11
r7=r7-A*r9-B*r10

r7-=V[4]*r11
K0,L0=W[2],W[1]
J=L[3]-K0*g*w-L0
H=h/w
N=(V[4]*P[11]-P[7])/w
M=(J-P[11])/w
R5=r5-g*w*r6
R3=r3-K0*r5-L0*r6-M*w*r6
S_5=(S5-g*w*S6)/w
S_3=(S3-K0*S5-L0*S6-M*w*S6)/w
def strip(pp):
 return pp-(pp.derivative(8).derivative(3)*r10+pp.derivative(8).derivative(9)*r9/w)/2
RR=[r11/w,r7/w,strip(R5)/w,strip(R3)/w]
B0=[(RR[0].derivative(8))/x,(RR[1].derivative(8)+S7/w)/x,(RR[2].derivative(8)+S_5)/x,(RR[3].derivative(8)+S_3)/x]
assert B0[0]==-H and B0[1]==J/w
E=[S7/w,S6,S_5,S_3,r10,r9/w,r6.derivative(8),r6.subs({8:0})]+[v0.subs({8:0}) for v0 in RR]+B0
def jet(pp,k,wt):
 return ctx.from_dict({m:v for m,v in pp.to_dict().items() if sum(i*j for i,j in zip(m,wt))==k})

# a,u,t bare leading
def sh(pp):
 return pp.compose(a+(2*y-n)/3,b+fmpq(2,5),d,s,g,x,t+(2*y-n)/18,u+(2*y-n)/9,c,r,y,n,m,p,q,w,i,j,k,l,m1,m2)
P0=[sh(pp) for pp in E]
weights=(8,6,4,4,4,4,8,8,0,8,2,2,4,4,6,3,8,6,10,8,12,10)

def sub(pp,idx,vv):
    v=list(ctx.gens())
    v[idx]=vv
    return pp.compose(*v)


def orders(v):
    return (2*v,min(3*v,6),v,v,4,v,2*v,2*v,0,2*v,2,2,4,4,6,3,8,6,10,8,12,10)


def lower(v):
    z=min(3*v,6)
    return (4,2*v,z,2*v,v,2*v,2*v,2*v,z,4,z,2*v,2*v,z,2*v,v)


def bounds():
    for v in (1,2,4):
        wt=orders(v)
        for ii,(pp,k0) in enumerate(zip(P0,lower(v))):
            assert min(sum(i*j for i,j in zip(mon,wt)) for mon in pp.monoms())>=k0,ii
    assert orders(4)==weights
    print('All 16 support bounds verified on both intervals.')


def finite():
    # Use unshifted a,u,t here. Keep r7-A*r9-B*r10-C*r11.
    original=[S7/w,S6,S5/w,S3/w,r11/w,r10,r9/w,r7/w,r6,r5/w,r3/w]
    J0=[sub(pp,1,b+fmpq(2,5)) for pp in original]
    cut=(4,2,3,2,3,1,2,4,2,3,2)
    for pp,kk in zip(J0,cut):
        assert min(sum(i*j for i,j in zip(mon,orders(1))) for mon in pp.monoms())>=kk
    Q=[jet(pp,kk,orders(1)).subs({15:0}) for pp,kk in zip(J0,cut)]
    assert 27*Q[5]==54*c*s-5*d-9*s
    for idx,var in [(1,7),(3,0),(2,1)]:
        coeff=Q[idx].derivative(var)
        assert coeff.is_constant() and coeff
        Q=[sub(pp,var,ctx.gen(var)-Q[idx]/coeff) for pp in Q]
    Q[10]-=Q[8]/5
    Q[9]-=(n-y)*Q[5]/5
    four=[Q[k] for k in (4,6,9,10)]
    lines=[sub(sub(pp,2,(54*c-9)/5),3,O) for pp in four]
    assert all(not v0.derivative(9).derivative(9) for v0 in lines)
    M=[p0.derivative(9)*p1-p1.derivative(9)*p0 for p0,p1 in combinations(lines,2)]
    res=[M[0].resultant(M[ii],5) for ii in (1,2,5)]
    assert all(pp and all(not pp.derivative(vv) for vv in range(22) if vv!=8) for pp in res)
    assert res[0].gcd(res[1]).gcd(res[2])==1
    assert [pp.subs({2:0,3:0}) for pp in four]==[
        x*(90*c*x**2-10*r-7*x**2)/90, -(-54*c*r+9*r+x**2)/27,
        x*(-270*c*r+36*c*x**2+10*r-3*x**2)/270,
        -(108*c*r+27*c*x**2-3*r-x**2)/81]
    assert [Q[k].subs({2:0,3:0,5:0,9:0}) for k in (0,7)]==[
        2*g/3, (240*g-48*m-5*n**2-40*n*y+60*p+40*y**2-972*(t-(2*y-n)/18)**2)/4860-2*c*g/3]
    print('Finite c: eliminant degrees', [int(pp.total_degree()) for pp in res], 'gcd 1.')
def polar():
    cut={0:0,3:0,4:0,9:0,**{vv:0 for vv in range(10,22)}}
    assert [pp.subs(cut) for pp in [E[3],E[6],RR[2].derivative(8),RR[3].derivative(8)]]==[
        -5*(8*b-3)*(3*d**2+3*d*x+x**2)/3, -2*(d**2+t),
        (120*b*d**3-5*b-45*d**3+2)/3, 5*d**2*(8*b-3)]
    L0=[jet(pp,kk,orders(1)).subs({3:0,9:0}) for pp,kk in zip(P0,lower(1))]
    assert L0[3]==-(a+3*d*d+3*d*x+x*x)/3
    assert L0[12]==-a and L0[15]==-d-x/3
    assert L0[2].subs({5:0})==5*b/3-2*a*d-d**3
    assert [sub(sub(L0[ii],0,-3*d*d),1,-3*d**3).subs({5:0}) for ii in (8,11)]==[
        -d**3/9,11*d**2/54]
    R=[jet(pp,k0,weights).subs({3:0,4:0,9:0,15:0}) for pp,k0 in zip(P0,lower(4))]
    assert R[0]==0
    for idx,var in [(2,1),(3,0),(15,2)]:
        co=R[idx].derivative(var)
        assert co.is_constant() and co
        R=[sub(pp,var,ctx.gen(var)-R[idx]/co) for pp in R]
    assert R[9]==(-48*m-5*n**2-40*n*y+60*p+40*y**2)/4860
    assert R[13].derivative(17)==fmpq(1,2)
    lhs=[R[ii]*R[13]-R[9]*R[ii+4] for ii in (8,10)]
    check=7*lhs[0]-30*lhs[1]
    assert not check.derivative(5)
    assert check.derivative(16)==-fmpq(48,5)*R[9]
    print('Polar c: the final linear obstruction has a nonzero Y24 slope.')


if __name__=='__main__':
    bounds()
    finite()
    polar()
