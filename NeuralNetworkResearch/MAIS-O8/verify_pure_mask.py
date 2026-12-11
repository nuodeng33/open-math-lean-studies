"""Exact arithmetic checks of pure-mask invariant and certified direction integral.
No simulation-based inference of infinite-time convergence.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd,isqrt
from random import Random
from functools import lru_cache


def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm2(x):return dot(x,x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def mul(a,x):return tuple(a*b for b in x)
def data(L):return [((1,p,c),1 if c>p else -1) for p in range(L+1) for c in range(1,L+1) if p!=c]

def exact_updates():
    rng=Random(20261211);count=0;outside_E=0
    for L in (4,5,8,16):
        B=2*L+1;eta=Q(1,512*B**3);D=data(L)
        # Generate masks of a single class, and choose a rational readout
        # strictly above the pairwise Gram certificate threshold.
        for _ in range(60):
            while True:
                u=tuple(Q(rng.randint(-24,24),8) for _ in range(3))
                J=[(x,y) for x,y in D if dot(u,x)>0]
                if J and len({y for x,y in J})==1:break
            y=J[0][1];Acrit2=max(dot(u,x)*dot(u,z)/dot(x,z) for x,_ in J for z,_ in J)
            # A rational upper approximation to the square root; r_i
            # then satisfies the Gram inequalities exactly.
            K=1<<16;Ac=Q(isqrt((Acrit2*K*K)//1)+1,K)
            A0=Ac+Q(1,32);A=A0
            if norm2(u)>(1-Q(1,32))*A*A:outside_E+=1
            rr={x:dot(u,x)/Ac for x,_ in J};gap=A0-Ac
            assert all(r>0 and r*r<=norm2(x) for x,r in rr.items())
            assert all(r*s<=dot(x,z) for x,r in rr.items() for z,s in rr.items())
            for k in range(20):
                live=[x for x,_ in D if dot(u,x)>0]
                assert all(x in rr for x in live)
                # Only test arbitrary nonnegative controls with total <=1.
                if not live:break
                beta=[Q(rng.randint(1,8),8*len(live)) for x in live]
                S=sum(b*dot(u,x) for x,b in zip(live,beta));g=tuple(sum(b*x[j] for x,b in zip(live,beta)) for j in range(3))
                Ap=A-eta*S;up=add(u,mul(-eta*A,g))
                assert Ap>0 and Ap<=A
                assert all(dot(up,x)<=dot(u,x) for x,_ in D)
                assert all(dot(up,x)<=r*(Ap-gap) for x,r in rr.items())
                if any(dot(up,x)>0 for x,_ in D):assert Ap>gap
                else:assert Ap>=(1-eta*B)*gap
                A,u=Ap,up;count+=1
    print('Exact pure-mask updates:',count,'initial states outside old readout-dominance region:',outside_E)
    # Singleton exit theorem in normalized coordinates (independent of labels).
    n=0
    for A,Z,h in product([Q(i,8) for i in range(1,33)],[Q(i,8) for i in range(1,33)],[Q(1,100),Q(1,5),Q(3,4),Q(99,100)]):
        Ap=A-h*Z;Zp=Z-h*A
        assert Ap-Zp==(1+h)*(A-Z) and Ap+Zp==(1-h)*(A+Z)
        if A>Z:assert Ap>0
        elif A<Z:assert Zp>0
        else:assert Ap==Zp>0
        n+=1
    print('Exact singleton phase identities:',n)

@lru_cache(None)
def atan_small(x,bits=70):
    assert 0<=x<=Q(1,2)
    total=term=x;k=0
    while True:
        k+=1;term*=x*x*Q(2*k-1,2*k+1)
        other=total+(-1)**k*term
        if term<=Q(1,1<<bits):return min(total,other),max(total,other)
        total=other
@lru_cache(None)
def pib():
    a,b=atan_small(Q(1,5));c,d=atan_small(Q(1,239));return 16*a-4*d,16*b-4*c

def atan(x):
    if x<0:
        l,h=atan(-x);return -h,-l
    if x<=Q(1,2):return atan_small(x)
    pl,ph=pib()
    if x<=2:
        l,h=atan((x-1)/(x+1));return pl/4+l,ph/4+h
    l,h=atan(1/x);return pl/2-h,ph/2-l

def sqrtb(x):
    k=1<<64;n=isqrt((x*k*k)//1);return Q(n,k),Q(n+1,k)
def angle(x,y):
    d=dot(x,y);assert d>0
    l,h=sqrtb(Q(norm2(x)*norm2(y)-d*d,d*d));return atan(l)[0],atan(h)[1]
def dead_mass(L):
    V=[(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
    vals=[angle(x,y) for x,y in zip(V,V[1:]+V[:1])];pl,ph=pib()
    return Q(1,2)-sum(h for l,h in vals)/(4*pl), Q(1,2)-sum(l for l,h in vals)/(4*ph)
def dominance_mass():
    # delta=1/512; phi=atan(sqrt(31/32)); sin(phi)cos(phi)=sqrt(31/32)/(1+31/32)
    l,h=sqrtb(Q(31,32));pl,ph=pib()
    return 2*(atan(l)[0]-h/Q(63,32))/ph,2*(atan(h)[1]-l/Q(63,32))/pl


def direction_integral(L,N=64,J=128):
    """Certified lower measure of D-complement, |a|/||u||<1,
    and (pure wrong-mask certificate W or old direction cone C).
    6 cube faces, N^2 boxes per face; all tests on entire boxes.
    Ratio integral uses right-endpoint sum with pi < 22/7.
    All masses rounded DOWN onto a dyadic grid before summation.
    """
    B=2*L+1;D=data(L);X=[x for x,y in D];Y=[y for x,y in D]
    grams=[[dot(x,z) for z in X] for x in X]
    qlo=[Q(0)]*(J+1)
    for j in range(J-1,-1,-1):
        qlo[j]=qlo[j+1]+Q(7,11*J)/(1+Q(j+1,J)**2)**2
    den=1<<48
    sw=sc=su=sfull=0;nc=0;nw=0;nu=0
    pl,ph=pib();p1=Q(1,4)-1/(2*pl)
    assert p1>Q(9,100)
    def mass_add(dens,j):return (dens*qlo[j]*den)//1
    def level_sqrt_ratio(num,dem):
        # smallest j>=0 with (j/J)^2 >= num/dem, using integer comparisons.
        n=num*J*J; q=isqrt(n//dem)
        return q+int(q*q*dem<n)
    for axis,s in product(range(3),(-1,1)):
        d0,d1=[d for d in range(3) if d!=axis]
        for i,j in product(range(N),repeat=2):
            lo=[0]*3;hi=[0]*3;lo[axis]=hi[axis]=s*N
            lo[d0]=-N+2*i;hi[d0]=lo[d0]+2
            lo[d1]=-N+2*j;hi[d1]=lo[d1]+2
            nmin=sum((0 if a<=0<=b else min(abs(a),abs(b)))**2 for a,b in zip(lo,hi))
            nmax=sum(max(a*a,b*b) for a,b in zip(lo,hi));assert nmin>=N*N
            Zl=[dot(lo,x) for x in X];Zh=[dot(hi,x) for x in X] # all x>=0
            if max(Zl)<=0:continue  # require nondead across cell
            active=[k for k,z in enumerate(Zh) if z>0]
            # D outside E; both signs independently, never double-count.
            # max sqrt ratio^2 <= max Zh_i Zh_j / (nmin Gram_ij).
            pure=len({Y[k] for k in active})==1
            wlevels={-1:J,1:J};clevels={-1:J,1:J}
            if pure:
                num,dem=0,1
                for k in active:
                    for l in active:
                        a=Zh[k]*Zh[l];b=nmin*grams[k][l]
                        if a*dem>num*b:num,dem=a,b
                wlevels[-Y[active[0]]]=min(J,level_sqrt_ratio(num,dem))
            tl=lo[2]-hi[1];th=hi[2]-lo[1]
            for sign,tmin in ((1,tl),(-1,-th)):
                if tmin>0 and B*B*tmin*tmin>=nmax:
                    clevels[sign]=min(J,level_sqrt_ratio(8*nmax-tmin*tmin,8*nmax))
            # Uniform direction measure >= N / (pi * nmax * sqrt(nmax)).
            sqrtceil=isqrt(nmax);sqrtceil+=int(sqrtceil*sqrtceil<nmax)
            dens=Q(7*N,22*nmax*sqrtceil)
            for sign in (-1,1):
                w=wlevels[sign];c=clevels[sign];u=min(w,c)
                sw+=mass_add(dens,w);sc+=mass_add(dens,c);su+=mass_add(dens,u)
                if w<J:sfull+=(dens*(qlo[w]+Q(9,100))*den)//1
                nw+=int(w<J);nc+=int(c<J);nu+=int(u<J)
    w,c,u=Q(sw,den),Q(sc,den),Q(su,den)
    dl,dh=dead_mass(L);el,eh=dominance_mass()
    base=dl+(1-dl)*el
    assert u>=max(w,c)>0
    total=base+u
    wf=Q(sfull,den);freeze=dl+wf
    assert wf>w
    print('  certified W full mass lower',float(wf),'D-or-W width-two freezing mass lower',float(freeze**2))
    print('L=',L,'cube N=',N,'ratio J=',J,'certified disjoint W mass >=',float(w),'old cone extra >=',float(c),'union extra >=',float(u),'accepted sign-cells',nw,nc,nu)
    print('  exact dyadic union mass lower numerator / 2^48:',su)
    print('  certified baseline lower (display)',float(base),'new one-unit lower',float(total),'width-two lower',float(total**2))
    return total


def probe_tie_exceptions(L):
    h=(L+1)//2;D=data(L);rays=set()
    for (a,p,c),y in D:
        u=(h*c,-c,p-h);g=gcd(gcd(*u[:2]),u[2]);u=tuple(i//g for i in u);rays.update((u,mul(-1,u)))
    exceptions=set();persist=[];support=0
    for u in rays:
        Z=[max(0,dot(u,x)) for x,y in D]
        assert dot(u,(1,h,0))==0 and any(dot(u,x)==0 for x,y in D)
        if not any(Z):support+=1;continue
        A=sum(Q(z,L) for z,(x,y) in zip(Z,D) if x[2]==L)
        C=sum(Q(z*y,L*L) for z,(x,y) in zip(Z,D))
        if A==C==0:persist.append(u)
        elif A!=C:
            e=A/(A-C)
            if 0<e<=1:exceptions.add(e)
    print('L=',L,'probe-tied rays=',len(rays),'supporting=',support,'persistent=',len(persist),'exceptional eps=',len(exceptions))
    if L==4:
        assert not persist and exceptions=={Q(4,11),Q(16,25),Q(48,67),Q(24,29),Q(13,14)}
        print('  L=4 exact exceptional values:',', '.join(map(str,sorted(exceptions))))
    return persist,exceptions

if __name__=='__main__':
    exact_updates()
    for L in (4,5,8,16):probe_tie_exceptions(L)
    for L in (4,8,16):direction_integral(L,64,128)
    print('ALL EXACT CHECKS PASS')
