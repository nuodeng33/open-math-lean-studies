"""Large t, F=1 and small or unit G/omega. Full support verification and exact QQ gcd."""
from reflection_free_rows import section,sub,add,scale,div,mul,fmpq_mpoly_ctx
from flint import fmpq
ctx=fmpq_mpoly_ctx.get(('a','b','d','s','o','e','t','p','c','r','y','n','m','w','v','z','i','j','k','l','u','X','D','q','h','K','lam','g')+tuple('y'+str(vv) for vv in range(21)))
a,b,d,s,o,e,t,p,c,r,y,n,m,w,v,z,i,jj,kk,ll,u,X,D,q,h,K,lam,g,*labels=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
Y=[Z]*32+[O];sigma=a
Y[29]=o*sigma;Y[30]=y;Y[27]=o*n;Y[28]=m;Y[25]=o*v;Y[26]=z
Y[24]=i;Y[23]=o*jj;Y[22]=kk;Y[21]=o*ll
for vv,val in enumerate(labels):Y[vv]=val*(o if vv%2 else O)
a=(3*y-K)/8;b=(3*sigma-lam)/8;T,V,W,L,P,H=section(Y,a,b*o,d,O,g*o,Z)
T[3]-=o*p/2
P=div(sub(Y,mul(mul(T,T),V)),T)[0]
L=div(T,V)[1]
A,B,k,l=V[6],V[5],W[2],W[1]
assert P[11]==o*p and P[9]==A*o*p and P[10]==0
N=(V[4]*P[11]-P[7])/o
J=(L[3]-k*g*o-l)/o
U=[Z,B-l,A-k,Z,O]
D0=add(T,scale(W,t),[c,r*o,s])
Q,R=div(Y,D0)
r11,r10,r9,r7,r6,r5,r3=[(R[ii]-R[8]*(V+[Z]*3)[ii])/(o if ii%2 else O) for ii in (11,10,9,7,6,5,3)]
r9-=A*r11
r7-=A*r9+B/o*r10+V[4]*r11
r3-=k*r5+l/o*r6
def adj(pp):
    return pp-(pp.derivative(8).derivative(3)*r10+pp.derivative(8).derivative(9)*r9)/2
def conv(pp,deg,rev=False):
    out={}
    for m0,cc in pp.to_dict().items():
        m0=list(m0)
        if rev:m0[5]=3-m0[5]
        m0[21]=m0[3]+m0[9];m0[22]=m0[9];m0[23]=m0[8];m0[24]=deg-2*m0[8]-m0[6]-m0[21]
        m0[3]=m0[6]=m0[8]=m0[9]=0
        assert min(m0)>=0
        assert tuple(m0) not in out
        out[tuple(m0)]=cc
    return ctx.from_dict(out)
x=ctx.gen(5)
C8=sub(V,add(scale(U,x),[u]))
Dp,S=div(Q,C8)
assert S[5].derivative(20)==o*g and S[6].derivative(20)==1
S=[pp.subs({20:0}) for pp in S]
H=H/o
M=J-p
S5=conv(S[5]/o-g*S[6],1,True)

A11,A10,A9,A7,A6,A5,A3=[conv(pp,ii) for pp,ii in zip([r11,r10,r9,r7,adj(r6),adj(r5),adj(r3)],(2,3,3,2,3,3,3))]

def bounds(bb):
    # ord(scale)=2, ord(max(scale^2, |g|))=2*bb
    v0=2+bb
    wt=(0,0,0,0,3*v0,2,0,2+2*bb,0,0,2*v0,2*v0,4*v0,0,4*v0,6*v0,
                    8*v0,6*v0,10*v0,8*v0,0,2,2*bb,2,4,2,2+2*bb,2*bb)
    return wt+tuple(v0*(32-ii-(3 if ii%2 else 0)) for ii in range(21))


def initial(pp,base,coef):
    def delta(mm,bb):
        return sum(aa*qq for aa,qq in zip(mm,bounds(bb),strict=True))-2*(base+bb*coef)
    for mon in pp.monoms():
        assert min(delta(mon,0),delta(mon,2))>=0
    def parts(endpoints):
        return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items()
                              if all(delta(mm,bb)==0 for bb in endpoints)})
    return [parts((0,)),parts((2,)),parts((0,2))]


def check_unit_odd():
    # Each monomial of psi+3*d*H either has a small cofactor of K or
    # lambda, or contains sigma*rho^2 (or an odd normalized label).
    psi=J+p/2+3*d*H
    for mm in psi.monoms():
        if mm[25]+mm[26]:
            assert sum(mm[ii] for ii in (4,10,11,12,14,15,16,17,18,19,25,26))>=2
        elif mm[11]+mm[14]+mm[17]+mm[19]:
            continue
        elif mm[0] and mm[10]+mm[12]+mm[15]+mm[16]+mm[18]:
            continue
        else:
            assert mm[0]>=3 and mm[4]>=2


def rows_at_scale():
    assert H==(15*K*lam+8*n-7*sigma*y)/24
    data=[(J+p/2,1,1),(N,0,1),(A10,2,0),(A9,2,1),(A11,2,1),(A7,1,1),
                            (A6,1,0),(A5,1,1),(A3,2,1),(S5,3,1)]
    # Check the one order-two coefficient needed when G/omega is a unit.
    mixed=A3-H+4*D*X**2+q*(2*J-p)
    assert not mixed%h
    at_zero={ii:0 for ii in range(49) if ii not in (0,2,22,27)}
    assert (mixed/h).subs(at_zero)==-4*g/3
    both=[initial(poly.subs({0:1}),base,coef) for poly,base,coef in data]
    for lo,hi,mid in both:
        assert lo==mid
    assert not (A9-D*A10)%h
    check=initial(((A9-D*A10)/h).subs({0:1}),0,1)
    assert check==[D-g,D-g-X**2/8+h/24,D-g]
    for which in [0,1]:
        j0,n0,z10,z9,z11,z7,z6,z5,z3,b5=[triple[which] for triple in both]
        assert z10==2*X*q-h and z6==K-3*X-2*q and n0==-2*g/3
        if which==0:
            assert j0==0 and z5==lam-3*D*X-2*g*q
            assert z7==-2*D*X+K*g-2*X*g-2*g*q/3+lam+3*p/2
            assert z3==H.subs({0:1})-4*D*X**2-4*g*h/3+2*p*q
            assert z11==2*D*X**2-2*g*h/3-p*q
        else:
            assert j0==-5*K**3/1024
        yield which,[j0-p/2,n0,H.subs({0:1}),z11,z7,z5,z3,b5]


def replace(pp,idx,vv):
    values=list(ctx.gens())
    values[idx]=vv
    return pp.compose(*values)


def eliminate(which,cols):
    jj0,NN,HH,f11,f7,f5,f3,s5=cols
    assert f5.derivative(26)==1
    def cut(poly):
        for idx,value in [(11,3*w-15*K*lam/8+7*y/8),(26,lam-f5),
                                                                                (22,g+which*(X**2/8-h/24)),(24,2*X*q),(25,3*X+2*q)]:
            poly=replace(poly,idx,value)
        return poly
    assert cut(f7).derivative(7)==fmpq(3,2)
    pv=p-2*cut(f7)/3
    def step(poly):
        return replace(cut(poly),7,pv)
    assert step(f3).derivative(13)==1
    hv=w-step(f3)
    def red(poly):
        return replace(step(poly),13,hv)
    F1=red(f11)
    F2=red(p*jj0-HH*NN)
    if not which:
        assert F1==2*g*(9*X**2+10*q**2)/9
        assert F2==8*g**2*(18*X**2+6*X*q+5*q**2)/81
        return
    assert pv==-(789*X**3+810*X**2*q+6144*X*g+1308*X*q**2+10240*g*q+120*q**3)/4608
    assert F1==(3456*X**4+63*X**3*q+27648*X**2*g+2686*X**2*q**2+
                                                        3924*X*q**3+30720*g*q**2+360*q**4)/13824
    assert F2.subs({23:0,21:1,27:fmpq(-1,8)})==fmpq(1393,2359296)
    J1=red(jj0)
    B5=red(s5)
    A0,A1=[pp.subs({23:1}) for pp in (F1,F2)]
    m0=A0.subs({27:0})
    m1=A0.derivative(27)
    assert A0==m0+m1*g and m1.gcd(m0)==1
    def eval_frac(poly,idx,num,den):
        k0=poly.degrees()[idx]
        out=Z
        for mon,cc in poly.to_dict().items():
            expo=mon[idx]
            rest=mon[:idx]+(0,)+mon[idx+1:]
            out+=ctx.from_dict({rest:cc})*num**expo*den**(k0-expo)
        return out
    R10=eval_frac(A1,27,-m0,m1)
    assert R10.gcd(m0*m1)==1
    B5=eval_frac(B5.subs({23:1}),5,J1.subs({23:1}),NN)
    R17=eval_frac(B5,27,-m0,m1)
    for poly,deg in [(R10,10),(R17,17)]:
        assert poly.degrees()[21]==deg and poly.total_degree()==deg
        assert all(not pp for jj,pp in enumerate(poly.degrees()) if jj!=21)
    assert R10.gcd(R17)==1
    print('Full support, two faces, q=0, all pivots and degrees 10,17 checked. QQ gcd 1.')


if __name__=='__main__':
    check_unit_odd()
    for which,cols in rows_at_scale():
        eliminate(which,cols)
