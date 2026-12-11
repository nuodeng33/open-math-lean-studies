"""Exact rational checks for the tilted-probe O8 continuation.
Controlled residuals check algebraic inequalities; they are not simulated
Logistic trajectories. The actual-GD claims are in the companion proof.
"""
from fractions import Fraction as Q
from random import Random
from math import atan, pi, acos, sqrt

v=(0,-1,1)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def n2(x): return dot(x,x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def mul(a,x): return tuple(a*b for b in x)
def data(L):
    return [((1,p,c),1 if c>p else -1) for c in range(1,L+1)
            for p in range(L+1) if p!=c]
def locked(A,b,B):
    t=dot(b,v);I=n2(b)-A*A
    return A>0 and t>0 and n2(b)<=B*B*t*t and -B*B*t*t<=I<=t*t/8

def geometry():
    count=0
    for L in range(4,65):
        h=(L+1)//2;B=2*L+1; xp=(1,h,0); anchor=(1,h,1)
        eta=Q(1,512*B**3);e=Q(1,16*h)
        assert 5*eta*B**3<Q(1,64)
        assert (Q(1,4)-Q(3,2)*eta*B**3)/(1+2*eta*B**2)>Q(1,8)
        assert 5*eta*B*B<Q(1,2)
        for x,y in data(L):
            if y>0 or x==anchor:
                lam=Q(x[1]+x[2],h)
                assert Q(1,h)<=lam<=4
                assert x[2]-(1+e)*abs(1-lam)>=Q(5,16)*lam
                assert add(mul(lam,xp),(1-lam,-x[2],x[2]))==x
                count+=1
            if y<0:
                p,c=x[1:];lam=Q(L,p+c);k=lam*p
                assert abs(1-lam)<k/2 and k>=Q(L,2)
                assert dot(x,xp)>=h*(p-c)
    print('Exact tilted comparison inequalities (L=4..64):',count)

def sampled():
    rng=Random(20261211);count=strip=outside=negdepth=0
    for L in (4,5,8,16):
        h=(L+1)//2; B=2*L+1;eta=Q(1,512*B**3)
        xp=(1,h,0);anchor=(1,h,1);D=data(L);eps=Q(1,5)
        weights=[Q(1-eps,L)*int(x[2]==L)+Q(eps,L*L) for x,y in D]
        omega=Q(eps,L*L);mu=eta*omega/(8*B);rho=Q(1,8)
        for _ in range(160):
            units=[]
            for _ in range(rng.randrange(1,6)):
                s=rng.choice((-1,1));t=Q(rng.randrange(1,13));r=Q(rng.randrange(-16,17),16)
                z=Q(rng.randrange(-32,33),16)
                if s<0:z=min(z,-rho)
                b0=r*t;b1=(z*t-b0)/h;b=(b0,b1,t+b1)
                A=4*t;assert locked(A,b,B)
                units.append((s*A,mul(s,b)))
            def f(x,us):return sum(a*max(0,dot(u,x)) for a,u in us)
            F=f(xp,units);T=tn=P=M=Q(0);near=[]
            for a,u in units:
                t=dot(v,mul(1 if a>0 else -1,u));A=abs(a);w=dot(u,xp)
                flag=a<0 or w>=-t/4;near.append(flag)
                if flag:T+=A*t
                if a<0:
                    tn+=A*t;M+=A*w;assert w>=rho*t
                else:P+=A*max(0,w)
            assert F==P-M and M>=rho*tn
            for x,y in D:
                if y>0 or x==anchor:
                    lam=Q(x[1]+x[2],h)
                    assert f(x,units)>=lam*(F+T/16)
            inside=F>=-T/32
            beta=[w*(omega/(128*B*B) if y>0 and inside else Q(rng.randrange(1,9),8))
                  for (x,y),w in zip(D,weights)]
            if inside:beta[D.index((anchor,-1))]=omega/2
            rp=sum(b for b,(_,y) in zip(beta,D) if y>0)
            up=[];tnp=Pp=Mp=Q(0)
            for flag,(a,u) in zip(near,units):
                s=1 if a>0 else -1;A=abs(a);t=dot(v,mul(s,u));w=dot(u,xp)
                g=tuple(sum(b*y*x[d] for b,(x,y) in zip(beta,D) if dot(u,x)>0) for d in range(3))
                ap=a+eta*dot(u,g);uu=add(u,mul(eta*a,g));wp=dot(uu,xp);tp=dot(v,mul(s,uu))
                assert locked(s*ap,mul(s,uu),B)
                assert abs(ap*max(0,wp)-a*max(0,w))<=5*eta*B**3*A*t
                if not flag:assert w<0 and wp<0
                if s<0:
                    assert wp>=rho*tp
                    negdepth+=1;tnp+=abs(ap)*tp;Mp+=abs(ap)*wp
                    assert A*w-abs(ap)*wp<=5*eta*B**3*A*t*rp
                else:
                    Pp+=ap*max(0,wp)
                    if inside and flag:
                        assert ap<=a and wp<=w-eta*A*omega/4
                up.append((ap,uu));count+=1
            Fp=f(xp,up)
            assert abs(Fp-F)<=5*eta*B**3*T
            assert tnp<=(1+5*eta*B*B)*tn
            if inside:
                assert Pp<=(1-mu)*P
                assert Fp-F<=-mu*P+5*eta*B**3*tn*rp
                strip+=1
            else:
                assert Fp<-T/64
                outside+=1
        print('L=',L,'step upper=',eta)
    print('Exact locked-unit updates:',count,'negative-depth checks:',negdepth)
    print('Probe strip / outside-strip checks:',strip,outside)

def live_cone():
    rng=Random(9);count=0
    for L in (4,5,8,16):
        h=(L+1)//2;B=2*L+1;eta=Q(1,8*B**3);D=data(L);xplus=(1,0,L)
        for _ in range(100):
            u2=Q(rng.randrange(1,17),4);u1=-Q(rng.randrange(1,17),4)
            u0=u2*Q(rng.randrange(-15,16),16);u=(u0,u1,u2);t=dot(u,v)
            # A=2t lies in the stated live cone for these vectors.
            A=2*t
            assert n2(u)<=2*t*t and n2(u)<=A*A<=16*n2(u)
            assert locked(A,u,B) and abs(u0)<=t and dot(u,xplus)>0
            beta=[Q(rng.randrange(1,9),8*len(D)) for _ in D]
            g=tuple(sum(b*y*x[d] for b,(x,y) in zip(beta,D) if dot(u,x)>0) for d in range(3))
            if any(y<0 and dot(u,x)>0 for x,y in D):assert dot(u,xplus)>=Q(L,4)*t
            up=add(u,mul(eta*A,g));assert dot(up,xplus)>0 and abs(up[0])<=dot(up,v)
            count+=1
    b=(pi/4-atan(0.25)-0.5+4/17)/(8*pi)
    def angle(x,y):return acos(dot(x,y)/sqrt(n2(x)*n2(y)))
    def polar(V):return 0.5-sum(angle(x,y) for x,y in zip(V,V[1:]+V[:1]))/(4*pi)
    L=4;V=[(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
    D=polar(V);D0=polar(V[:1]+[(1,2,0)]+V[1:])
    print('Exact live-cone anchor checks:',count)
    print('Scale-free live-cone mass (display):',b)
    print('L=4,m=2 exact subevent mass (display):',2*b*D)
    print('L=4,m=2 additional positive limiting mass (display):',b*(D-D0))

if __name__=='__main__':
    geometry();sampled();live_cone();print('ALL EXACT CHECKS PASS')
