"""All eleven rows around the 2/27 centre. o=normalized G, w=Y29/o.
Before rev, x is a dummy. Afterwards its slot represents e=1/alpha.
"""
from reflection_free_rows import fmpq_mpoly_ctx,section,div,add,mul,sub,scale
from flint import fmpq
ctx=fmpq_mpoly_ctx.get(('a','b','d','s','o','e','t','p','c','r','y','n','m','w','v','z','i','j','k','l','u')+tuple('y'+str(ii) for ii in range(21)))
a,b,d,s,o,e,t,p,c,r,y,n,m,w,v,z,i,jj,kk,ll,u,*labels=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
Y=[Z]*32+[O];Y[29]=w*o;Y[30]=y;Y[27]=w*o*n;Y[28]=m;Y[25]=w*o*v;Y[26]=z
Y[24]=i;Y[23]=w*o*jj;Y[22]=kk;Y[21]=w*o*ll
for idx,value in enumerate(labels):
    Y[idx]=value*(o*w if idx%2 else O)
T,V,W,L,P,h=section(Y,a,b*o,d,O,o,Z)
T[3]-=o*p/2
P=div(sub(Y,mul(mul(T,T),V)),T)[0]
L=div(T,V)[1]
A,B,k,l=V[6],V[5],W[2],W[1]
assert P[11]==o*p and P[9]==A*o*p and P[10]==0
N=(V[4]*P[11]-P[7])/o
J=(L[3]-k*o-l)/o
D=add(T,scale(W,t),[c+fmpq(2,27),r*o,s])
Q,R=div(Y,D)
r11,r10,r9,r7,r6,r5,r3=[(R[i]-R[8]*(V+[Z]*3)[i])/(o if i%2 else O) for i in (11,10,9,7,6,5,3)]
r9-=A*r11
r7-=A*r9+B/o*r10+V[4]*r11
U=[Z,B-l,A-k,Z,O]
x=ctx.gen(5)
C8=sub(V,add(scale(U,x),[u]))
Dp,S=div(Q,C8)
# raw S3 includes q3 mismatch from P11-x*h

assert S[6].derivative(20)==1
assert S[5].derivative(20)==o
assert S[3].derivative(20)==L[3]-o*p+2*(o*p-x*h)
S=[p0.subs({20:0}) for p0 in S]
def jet(pp,k0,wt):
    return ctx.from_dict({m:v0 for m,v0 in pp.to_dict().items() if sum(i*j for i,j in zip(m,wt))==k0})
def rev(pp,deg=3):
    assert pp.degrees()[5]<=deg
    return ctx.from_dict({m[:5]+(deg-m[5],)+m[6:]:cc for m,cc in pp.to_dict().items()})
S5=rev(S[5]/o-S[6])
S3=rev((S[3]-k*S[5]-l*S[6])/o-(J-p)*S[6])
E=[J-e*N,h/o-e*p,S5,S3,r11,r10,r9,r7,r6,r5,r3]

extra=tuple((32-vv-(3 if vv%2 else 0))//2 for vv in range(21))
wt=(1,1,2,2,2,1,1,1,3,2,1,1,2,1,2,3,4,3,5,4,0)+extra
def subvar(pp,idx,vv):
    v0=list(ctx.gens());v0[idx]=vv;return pp.compose(*v0)
def elim(L,i0,j0):
    co=L[i0].derivative(j0)
    assert co.is_constant() and co
    return [subvar(pp,j0,ctx.gen(j0)-L[i0]/co) for pp in L]

def replace_o(pp):
    assert all(m0[4]%2==0 for m0 in pp.monoms())
    return ctx.from_dict({m0[:4]+(m0[4]//2,)+m0[5:]:cc for m0,cc in pp.to_dict().items()})


def initial(polys,wt0,expected,pivots):
    low=[min(sum(ii*jj for ii,jj in zip(mon,wt0,strict=True)) for mon in pp.monoms()) for pp in polys]
    assert low==expected
    R=[replace_o(jet(pp,ii,wt0)) for pp,ii in zip(polys,low)]+list(ctx.gens())
    for i1,j1 in pivots:
        R=elim(R,i1,j1)
    return R


def check():
    assert all(all(mon[4]%2==0 and mon[20]==0 for mon in pp.monoms()) for pp in E)
    L0=(8*n-7*y)/24
    R0=initial(E,wt,[1,2,1,2,1,2,2,3,4,1,2],[
        (0,7),(4,6),(9,1),(2,0),(5,2),(6,9),(10,3),(7,8),(8,4)])
    assert R0[1]==(5920*e**2+480*e*w+9*w**2)/360+L0*w
    assert R0[3]==(9200*e**2+1120*e*w+33*w**2)/600-L0*w
    assert R0[1]+R0[3]==16*(55*e+3*w)*(65*e+3*w)/1800
    for den in [55,65]:
        assert 5920*9-480*3*den+9*den**2!=0
    assert R0[15].derivative(16)==-fmpq(1,4)
    assert not R0[15].derivative(4)
    print('First system: two transverse nonzero slopes. V_i = -1/4.')

    wt2=(4,4,2,2,2,4,4,4,3,2,1,1,2,7,2,3,4,3,5,4,0)+extra
    PS=[subvar(subvar(pp,0,a+3*y/8),6,t+y/16) for pp in E]
    R=initial(PS,wt2,[4,8,4,8,4,2,2,3,4,4,2],[
        (0,7),(5,2),(6,9),(10,3),(7,8),(8,4),(4,6),(2,0),(9,1)])
    F=R[15]
    assert F==R0[15].subs({5:0,13:0})
    assert F.derivative(16)==-fmpq(1,4)
    a0=R[11]
    assert a0==2*e/3-7*F/5
    assert R[1]==40*a0**2-4*e**2/3+L0*w
    assert R[3]==88*a0**2-128*a0*e/3+14*e**2/3-L0*w
    assert R[1]+R[3]==2*(8*a0-e)*(24*a0-5*e)/3
    assert [pp.derivative(5) for pp in (8*a0-e,24*a0-5*e)]==[fmpq(13,3),11]
    print('Deep system: two more transverse nonzero slopes. All target slots independent.')
    assert (2*3+2*15)==3*12


if __name__=='__main__':
    check()
