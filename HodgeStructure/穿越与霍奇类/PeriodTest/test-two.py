"""Independent rational mixed-jet check of the two rows in 42, no Lean imports."""
from fractions import Fraction as Q
from itertools import product

# Variables square to zero, so only set products of disjoint masks survive.
class Jet:
    def __init__(self,x):
        self.v = x if isinstance(x,list) else [Q(x)]+[Q(0)]*7
    def __add__(self,y):
        if not isinstance(y, Jet):
            y=Jet(y)
        return Jet([a+b for a,b in zip(self.v,y.v)])
    __radd__=__add__
    def __neg__(self):return Jet([-a for a in self.v])
    def __sub__(self,y):return self+-y
    def __mul__(self,y):
        if not isinstance(y, Jet):
            return Jet([a*y for a in self.v])
        p=[Q(0)]*8
        for i,x in enumerate(self.v):
            if x:
                for j,w in enumerate(y.v):
                    if not (i&j) and w:p[i|j]+=x*w
        return Jet(p)
    __rmul__=__mul__
    def __truediv__(self,y):
        if not isinstance(y, Jet):return self*Q(1,y)
        c=y.v[0]
        eps=(y-c)/(-c)
        return self*(Jet(1)+eps*(Jet(1)+eps*(Jet(1)+eps)))/c
    def __pow__(self,n):
        if n==0:return Jet(1)
        if n==1:return self
        h=self**(n//2)
        return h*h if n%2==0 else h*h*self

def rotate(P,word):
    rows=[[Jet(b) for b in r] for r in P]
    # In f(g(P)) first pull back along f and then along g.
    for i,c in enumerate(word):
        e=Jet([Q(j==1<<i) for j in range(8)])
        j=0 if c=='D' else 1
        for b in rows:b[j]+=e*b[j+1]
    return rows

def check(P,a,b):
    def term(word,k,n):
        (h,j,g),(x,u,s),(y,v,t)=rotate(P,word)
        L=x*v-u*y
        T=h*(u*t-s*v)-j*(x*t-s*y)+g*L
        B=(h*u-j*x)*y
        C=(h*v-j*y)*x
        return (T**k*(C**n-B**n)/L).v[(1<<len(word))-1]
    (h,j,g),(x,u,s),(y,v,t)=P
    T=h*(u*t-s*v)-j*(x*t-s*y)+g*(x*v-u*y)
    B=(h*u-j*x)*y
    C=(h*v-j*y)*x
    A=b*(x*v+u*y)*term('',a,b)-2*x*y*term('D',a,b)
    assert A==b*T**a*(C**b+B**b)
    z=lambda d:term(d,a-1,b+1)
    Z=(2*(b+1)**2*b*(u*t+s*v)*z('')-2*(b+1)*b*(x*t+s*y)*z('D')-
       4*(b+1)**2*u*v*z('E')+(x*v+u*y)*((b+1)*(b+2)*z('DE')-b*b*z('ED'))+
       x*y*(-2*(b+1)*z('DDE')+2*b*z('DED')))
    assert Z==(b+1)**2*(b+2)*T**a*(B**b-C**b)
    assert (b+1)**2*(b+2)*A + b*Z == 2*b*(b+1)**2*(b+2)*T**a*B**b
    return bool(T*B*C and B**b != C**b and B**b != -C**b)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('use assertions')
    pts=[((2,3,5),(7,11,13),(17,19,23)),
         ((1,0,1),(0,1,0),(1,0,0)),
         ((-2,1,5),(3,-1,7),(4,2,-3))]
    pairs=[(a,m-a) for m in range(3,22) for a in range(1,m)]
    nz=[check(P,a,b) for P,(a,b) in product(pts,pairs)]
    print('Arbitrary chart jet checks',len(nz),'nondegenerate',sum(nz))
    assert all(nz[:len(pairs)])
