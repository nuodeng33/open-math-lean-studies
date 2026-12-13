"""MF-25 J06: rule out complete A-index cancellation by six positive roots.
Run in the repository beside ../J05, or supply --j05 PATH. See README.
"""
import sys, hashlib, runpy
from pathlib import Path
if not __debug__:raise RuntimeError('assertions must be enabled')
j05=(Path(sys.argv[sys.argv.index('--j05')+1]) if '--j05' in sys.argv else
     Path(__file__).resolve().parents[1]/'J05'/'verify-j05-a-two-tails.py')
assert hashlib.sha256(j05.read_bytes()).hexdigest()=='11dc2c3e6ded959aa0e628a01023558cde82511325130ddd57736fee46d6b6c0'
env=runpy.run_path(str(j05))
P,Q,S,R,tau,w,hh,f,D,E=[env[k] for k in ('P','Q','S','R','tau','w','hh','f','D9','E9')]

# Universal identities, before any specialization: h1=-z/2, all higher
# coefficients of the reference radicand treated as indeterminates.
def universal():
    from flint import fmpq_mpoly_ctx
    ctx=fmpq_mpoly_ctx.get(('z','la','a','x','y')+tuple('r'+str(i) for i in range(2,12)))
    z,la,a,x,y,*r=ctx.gens()
    def rec(change):
        h=[ctx.constant(1),-z/2]
        for i,t in enumerate(r,2):
            h.append((t+change.get(i,0)-sum(h[j]*h[i-j] for j in range(1,i)))/2)
        return h
    h=rec({})
    k=rec({8:-4*a*z,9:2*la*z,10:2*x*z,11:2*y*z})
    assert k[8]==h[8]-2*a*z
    assert k[9]==h[9]+la*z-a*z**2
    t=h[10]-z*h[9]/2+2*a*z*h[2]+z*x
    b=h[11]-z*h[10]/2+h[2]*h[9]+2*a*z*h[3]+z*y
    assert k[10]==t+z*k[9]/2
    assert k[11]-z*k[10]/2==b-h[2]*k[9]
    assert 3*(4*k[11]-2*z*k[10])**2-50*z**2*k[10]**2==48*(b-h[2]*k[9])**2-50*z**2*(t+z*k[9]/2)**2
    print('Universal h8..h11 identities and D9 modulo f: pass')
universal()
# Bounds use only exact rational arithmetic and Bernstein positivity.
from math import comb
def basis(n):
    return [[Q(comb(j,i),comb(n,i)) for i in range(n+1)] for j in range(n+1)]
def pos(p,l,r,depth=5):
    l,r=Q(l),Q(r)
    assert l<r and p(l)>0 and p(r)>0,(l,r,p(l),p(r))
    z=p(P([l,r-l]))
    if all(sum(z[i]*c for i,c in enumerate(row))>0 for row in basis(z.degree())):return
    assert depth
    m=(l+r)/2
    pos(p,l,m,depth-1);pos(p,m,r,depth-1)
def small(p,l,r,c):
    pos(c-p,l,r); pos(c+p,l,r)
def dbound(p,v,c):
    # |(p(q)-p(u))/(q-u)| < c for 0<=u<=21/250, 0<=q<=v.
    n=p.degree()-1
    B=basis(n)
    co=[(i,j,p[i+j+1]*Q(21,250)**i*Q(v)**j) for i in range(n+1) for j in range(n+1-i)]
    cert=[sum(t*row[i]*col[j] for i,j,t in co) for row in B for col in B]
    assert max(abs(v0) for v0 in cert)<c,(c,min(cert),max(cert))

# Six distinct positive roots force these bounds.
r1=Q(21,250);r2=Q(171,20)
L=w*f.derivative()-f
pos(f+41*w,Q(83,1000),r2)
assert f(15)+41*15<0
assert D(11)<0 and D(10)>10*1000000
pos(460000*w**2-L,Q(17,2),11)
pos(L-460000*w**2,0,Q(1,1000))
pos(f+1000*w,Q(1,1000),r2)
assert L(3)>9*40000 and D(2)>2*25000
assert D(Q(1,10000))<Q(25000,10000)
print('Six-root geometry: Lambda<2450000, 0<a<460000, 1/1000<w2<8.55, 8.5<w4<15')

for i in range(10,12):
    hh.append((S[16-i]-w*R[16-i]/tau-sum((hh[j]*hh[i-j] for j in range(1,i)),P([])))/2)
G=hh[10]-w*f/2
F=hh[11]-w*hh[10]/2+hh[2]*f
def tail(p):
    return P(list(p)[1:])
d=F[0]/f[0]
e=G[0]/f[0]
assert 2<d<3 and 0<e<14
L0=tail(F)-d*tail(f)
L1=2*hh[3]+d*w
M0=tail(G)-e*tail(f)
M1=2*hh[2]+e*w
T0,T1=G,2*w*hh[2]
small(L0,0,r1,200)
small(L1,0,r1,Q(11,10))
pos(-L1-Q(99,100),0,Q(1,10000))
small(M0,0,r1,300)
small(M1,0,r1,6)
small(T0,0,r1,20)
small(T1,0,r1,Q(36,100))
print('First-root pole elimination and endpoint bounds pass')

for sign in (-1,1):
    dbound(T0+sign*L0,2,200000)
    dbound(T1+sign*L1,2,40)
    for a0 in (0,40000):
        dbound(T0+a0*T1+sign*(L0+a0*L1),3,5000000)
    for a0 in (0,460000):
        dbound(T0+a0*T1+sign*(L0+a0*L1),r2,160000000)
        F0=F+2*a0*w*hh[3]; G0=G+2*a0*w*hh[2]
        pos(w*G0+sign*F0-(9500000+27*a0)*w**2,10,15)
    for a0 in (40000,460000):
        F0=F+2*a0*w*hh[3]; G0=G+2*a0*w*hh[2]
        # U=F0'-2F0/w, V=wG0'-G0.
        wU=w*F0.derivative()-2*F0
        wV=w*(w*G0.derivative()-G0)
        pos(wV-wU,2,15)
        pos(wV+wU-30*a0*w,2,15)
print('Divided-difference, fourth-root separation and double monotonicity pass')

# Check the final linear margins at both endpoints of each a-range.
k0=Q(11,10)
def bounds(a0,t,X):
    lam=t*a0+1000
    assert 300+6*a0+14*lam<X
    return 3*lam+200+k0*a0+k0*(r1*X+20+Q(36,100)*a0)
for a0 in (0,460000):
    X=200000+40*a0
    assert bounds(a0,2,X)<25000+12*a0
    assert X+Q(25000+12*a0,10)<9500000+27*a0
for a0 in (0,40000):
    assert bounds(a0,3,5000000)<1000000
    assert 5000000+100000<9500000+27*a0
for a0 in (40000,460000):
    lam=r2*a0+1000
    assert 300+6*a0+14*lam<160000000
    err=k0*(16000+20+Q(36,100)*a0)
    assert 3*lam+200+k0*a0+err<28*a0
    assert 2*25000-200+Q(99,100)*a0-err>0
print('All scalar margins, including the transition thresholds, pass')

def sample(la,a,pts,sigs):
    # x=y=0. Use the unreduced square-root recursion with the new target.
    rr=R+4*tau*a*w**8-2*tau*la*w**7
    k=[P([1])]
    for i in range(1,12):
        k.append((S[16-i]-w*rr[16-i]/tau-sum((k[j]*k[i-j] for j in range(1,i)),P([])))/2)
    p=k[9]
    assert p==f+la*w-a*w**2 and env['positive'](p)==6
    test=3*(4*k[11]-2*w*k[10])**2-50*w**2*k[10]**2
    alt=48*(F+2*a*w*hh[3])**2-50*w**2*(G+2*a*w*hh[2])**2
    assert not (test-alt)%p and not p.gcd(test).degree()
    for i,(l,r,s) in enumerate(zip(pts,pts[1:],sigs)):
        l,r=Q(l),Q(r)
        assert l<r and p(l)*p(r)<0
        for j in range(28):
            mid=(l+r)/2
            assert p(mid)
            if p(l)*p(mid)<0:r=mid
            else:l=mid
        pos(s*test,l,r)
        pos((-1)**i*p.derivative(),l,r)
    z9=sum((-1)**i*s for i,s in enumerate(sigs))
    if '--cross' in sys.argv:
        az=env['az']
        pt=dict(enumerate([S[i] for i in range(15)]+[rr[i] for i in range(3,16)],7))
        t=[1,5,6,0,-1,0,-2,0,z9]
        assert az.total(pt)==(6+z9,t) and az.intervals(pt)==t
    print('Lambda,a =',la,a,': six roots, signs',sigs,'Z9 =',z9)
sample(100,1800,[0,Q(1,100),Q(1,10),2,20,30,40],[1,1,-1,-1,-1,-1])
sample(1000000,275000,[0,1,6,10,20,30,40],[1,-1,-1,-1,-1,-1])
print('Conclusion using J05: no Z9=-6, I_A>=2 on the generic locus, all Y7')
