from pathlib import Path
from sympy import resultant
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
P=lambda x:Poly(x,b,r,domain=QQ)
M0=Matrix([e6,e10]).jacobian((a,l,i))
AA,LL,II=M0[0,:].cross(M0[1,:]).applyfunc(expand)
M=Hmix.subs({a:AA,l:LL,i:II},simultaneous=True)
D=P(M.det(method='domain-ge'))
assert not D.is_zero
def cramer(j):
    Z=M.copy()
    Z[:,j]=-src
    return P(AA*Z.det(method='domain-ge'))
Nh,Nk,Nv=map(cramer,[0,1,3])
A,L,I=map(P,[AA,LL,II])
S=D-80*Nh
qnum=-((36*A-6*L)*Nh-6*A*Nk+2*A*Nv)
qden=A*S
tden=3*(2*A+L)*qden**3
tnum=A*((-10)*qden**3+72*qnum*qden**2-120*qnum**2*qden+64*qnum**3-6*P(r)*qnum*qden**2)+L*(15*qden**3-36*qnum*qden**2+20*qnum**2*qden)+2*I*qnum*qden**2
HH,KK,LL0,rr0,ii0,qq0,tt0=symbols('HH KK LL0 rr0 ii0 qq0 tt0')
polys={l:LL0,Hh:HH,Kh:KK,q:qq0,t:tt0,i:ii0,r:rr0}
s=1-80*HH
assert expand(z.subs(polys,simultaneous=True)-(s*qq0*(3-qq0)+(96-12*LL0)*HH-6*(2+LL0)*KK-Q(3,2)))==0
assert expand(w.subs(polys,simultaneous=True)-(Q(5,2)*s*(qq0-1)*(2*qq0-1)+tt0*(24*((LL0-1)*HH+KK)+Q(3,2)-Q(3,2)*s*qq0)))==0
assert expand(E18.subs(a,1).subs(polys,simultaneous=True)-((6+3*LL0)*tt0-(-10+72*qq0-120*qq0**2+64*qq0**3-6*qq0*rr0+15*LL0-36*LL0*qq0+20*LL0*qq0**2+2*ii0*qq0)))==0
assert expand(high23.subs(a,1)-(q*(1-80*Hh)+(36-6*l)*Hh-6*Kh+2*Vh))==0
Zn=S*A*qnum*(3*qden-qnum)+((96*A-12*L)*Nh-6*(2*A+L)*Nk-Q(3,2)*A*D)*qden**2
Wn=Q(5,2)*A*S*(qnum-qden)*(2*qnum-qden)*tden+tnum*qden*(24*((L-A)*Nh+A*Nk)*qden+Q(3,2)*A*(D*qden-S*qnum))
guard=A*D*S*(L+2*A)
def sat(F):
    while True:
        C=F.gcd(guard)
        if C.total_degree()==0:return F.primitive()[1]
        F=F.exquo(C)
Zn,Wn=map(sat,[Zn,Wn])
print("282 residual degrees b,r",[(f.degree(b),f.degree(r)) for f in [Zn,Wn]],flush=True)
Nj=cramer(2)
V=[Hh,Kh,Jh,Vh,l,i,q,t]
numer=[Nh,Nk,Nj,Nv,L,I,qnum,tnum]
denom=[D,D,D,D,A,A,qden,tden]
def clear(raw):
    f=Poly(expand(raw.subs(a,1)),*V)
    tts=f.terms()
    expo=[f.degree(v) for v in V]
    ans=P(0)
    for jj,c in tts:
        z0=P(c)
        for N0,D0,k,e0 in zip(numer,denom,jj,expo):
            z0*=N0**k*D0**(e0-k)
        ans+=z0
    return sat(ans)
T=clear(high17)
print("283 third residual degrees",T.degree(b),T.degree(r),flush=True)
from math import prod
from sympy import isprime
p0=10009
assert isprime(p0)
def columns(F):
    coll=[[0]*(F.degree(r)+1) for i in range(F.degree(b)+1)]
    for (i,j),c in F.terms():
        coll[i][j]=int(c.numerator)*pow(int(c.denominator),-1,p0)%p0
    return coll
def ev(f,x):
    u=0
    for c in reversed(f): u=(u*x+c)%p0
    return u
def res(a,b):
    h=1
    if len(a)<len(b):
        if (len(a)-1)*(len(b)-1)%2: h=-h
        a,b=b,a
    while len(b)>1:
        n,m=len(a)-1,len(b)-1
        if n*m%2: h=-h
        v=pow(b[-1],-1,p0)
        a=a.copy()
        for i in range(n-m,-1,-1):
            t=a[i+m]*v%p0
            if t:
                for j in range(m): a[i+j]=(a[i+j]-t*b[j])%p0
        a=a[:m]
        while a and a[-1]==0:a.pop()
        if not a:return 0
        h=h*pow(b[-1],n-len(a)+1,p0)%p0
        a,b=b,a
    return h*pow(b[0],len(a)-1,p0)%p0
def project(F,G):
    cf,cg=columns(F),columns(G)
    B=F.degree(b)*G.degree(r)+G.degree(b)*F.degree(r)
    assert B+len(cf[0])+len(cg[0])+10<p0
    pol=[0]; base=[1]; used=0; tested=0
    for x in range(p0):
        if not ev(cf[-1],x) or not ev(cg[-1],x):continue
        z=res([ev(c,x) for c in cf],[ev(c,x) for c in cg])
        if used>=B+1:
            assert ev(pol,x)==z
            tested+=1
            if tested==8: break
            continue
        w=(z-ev(pol,x))*pow(ev(base,x),-1,p0)%p0
        if len(pol)<len(base):pol.append(0)
        for i,e in enumerate(base):pol[i]=(pol[i]+w*e)%p0
        base=[(-x*base[0])%p0]+[(base[i-1]-x*base[i])%p0 for i in range(1,len(base))]+[1]
        used+=1
    assert used==B+1 and tested==8
    R=Poly.from_list(pol[::-1],r,modulus=p0)
    print('284 modular projection: interpolation bound',B,'degree',R.degree(),flush=True)
    return R
import json
from random import Random
rng=Random(50291)
for name, F in [('z',Zn),('w',Wn),('h17',T),('guard',guard)]:
    Path('mf285-input-'+name+'.json').write_text(json.dumps(columns(F)))
for count in range(30):
    a=[rng.randrange(1,p0) for _ in range(1+count%6)]
    bb=[rng.randrange(1,p0) for _ in range(1+count%5)]
    n,m=len(a)-1,len(bb)-1
    mat=[([0]*i+a[::-1]+[0]*(m-1-i)) for i in range(m)]+[([0]*i+bb[::-1]+[0]*(n-1-i)) for i in range(n)]
    assert res(a,bb)==int(Matrix(mat).det())%p0
u,v=project(Zn,Wn),project(Zn,T)
g=u.gcd(v)
G=project(Zn,guard)
def lcb(F):
    return Poly.from_dict({(jj,):int(c.numerator)*pow(int(c.denominator),-1,p0)%p0 for (i,jj),c in F.terms() if i==F.degree(b)},r,modulus=p0)
lg=lcb(Zn)*lcb(Wn)*lcb(T)*lcb(guard)
s=lg*G
new=g
while (d0:=new.gcd(s)).degree()>0: new=new.exquo(d0)
# This only identifies candidate supports, NOT their actual guarded fiber components.
print('285 projected gcd degree',g.degree(),'after removing guard or leading supports',new.degree(),flush=True)
print('285 surviving degrees',[(h.degree(),e) for h,e in new.factor_list()[1]],flush=True)
Path('mf285-projection-guard-data.json').write_text(json.dumps({s:[int(c) for c in f.all_coeffs()] for s,f in [('zw',u),('zt',v),('gcd',g),('zguard',G),('leading',lg),('remainder',new)]}))
