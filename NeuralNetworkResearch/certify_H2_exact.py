"""Exact global localization + interval Hessian certificate for H_2 at tau=1.
Requires certify_H2.py in same directory. All bounds rational, no float decisions.
"""
from fractions import Fraction as F
from certify_H2 import gain
from math import prod
import sympy as sp

class I:
    def __init__(self,a,b=None):self.a=F(a);self.b=F(a if b is None else b);assert self.a<=self.b
    @staticmethod
    def cast(v):return v if isinstance(v,I) else I(v)
    def __add__(self,v):v=I.cast(v);return I(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,v):return self+-I.cast(v)
    def __rsub__(self,v):return I.cast(v)+-self
    def __mul__(self,v):
        v=I.cast(v);a=[self.a*v.a,self.a*v.b,self.b*v.a,self.b*v.b];return I(min(a),max(a))
    __rmul__=__mul__
    def inv(self):assert self.a*self.b>0;return I(1/self.b,1/self.a)
    def __truediv__(self,v):return self*I.cast(v).inv()
    def __rtruediv__(self,v):return I.cast(v)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        if n==0:return I(1)
        if n%2==0:
            low=0 if self.a<=0<=self.b else min(abs(self.a),abs(self.b))**n
            return I(low,max(abs(self.a),abs(self.b))**n)
        return I(self.a**n,self.b**n)
    def __repr__(self):return f'[{float(self.a):.10g}, {float(self.b):.10g}]'

class J:
    def __init__(self,v,g=None,h=None):
        self.v=I.cast(v);self.g=tuple(map(I.cast,g or (0,0)));self.h=tuple(map(I.cast,h or (0,0,0)))
    @staticmethod
    def cast(v):return v if isinstance(v,J) else J(v)
    def __add__(self,w):
        w=J.cast(w);return J(self.v+w.v,[a+b for a,b in zip(self.g,w.g)],[a+b for a,b in zip(self.h,w.h)])
    __radd__=__add__
    def __neg__(self):return J(-self.v,[-a for a in self.g],[-a for a in self.h])
    def __sub__(self,w):return self+-J.cast(w)
    def __rsub__(self,w):return J.cast(w)+-self
    def __mul__(self,w):
        w=J.cast(w);v=self.v;u=w.v
        g=[self.g[i]*u+v*w.g[i] for i in range(2)]
        h=[self.h[k]*u+v*w.h[k]+self.g[i]*w.g[j]+self.g[j]*w.g[i] for k,(i,j) in enumerate(((0,0),(0,1),(1,1)))]
        return J(v*u,g,h)
    __rmul__=__mul__
    def inv(self):
        v=self.v;iv=v.inv();g=[-a*iv**2 for a in self.g]
        h=[2*self.g[i]*self.g[j]*iv**3-self.h[k]*iv**2 for k,(i,j) in enumerate(((0,0),(0,1),(1,1)))]
        return J(iv,g,h)
    def __truediv__(self,w):return self*J.cast(w).inv()
    def __rtruediv__(self,w):return J.cast(w)*self.inv()
    def __pow__(self,n):
        assert n>=0
        if n==0:return J(1)
        if n==1:return self
        v=self.v;g=[n*v**(n-1)*a for a in self.g]
        h=[n*(n-1)*v**(n-2)*self.g[i]*self.g[j]+n*v**(n-1)*self.h[k] for k,(i,j) in enumerate(((0,0),(0,1),(1,1)))]
        return J(v**n,g,h)

def expr(p,r,check=False):
    a=(1-p*p)/(1+p*p); b=2*p/(1+p*p)
    d=(1-r*r)/(1+r*r); c=2*r/(1+r*r)
    den=1+p+r-p*r
    L=2*p*(1-r)/den;K=2*r*(1-p)/den
    m=b/a;n=c/d
    if check:
        # positive vertex coordinates and the coactive cone crosses both exterior edges
        assert 0<L.v.a<=L.v.b<1 and 0<K.v.a<=K.v.b<1
        assert a.v.a>0 and b.v.a>0 and c.v.a>0 and d.v.a>0
        assert (a-b).v.a>0 and (d-c).v.a>0
        assert (K-m*L).v.a>0 and (L-n*K).v.a>0
    single=L**4/(12*a**3*b)+K**4/(12*d**3*c)
    # exact integral on the two triangles with offset vertices (0,0),
    # (L,mL),(L,K) and (0,0),(L,K),(nK,K)
    both=(L*(K-m*L)*(L*L+(m*L)**2+L*L+K*K+L*L+m*L*K)
        +K*(L-n*K)*(L*L+K*K+(n*K)**2+K*K+L*n*K+K*K))/12
    return single+both

def check_hessian(lo,hi):
    p=J(I(lo,hi),(1,0));r=J(I(lo,hi),(0,1)); H=expr(p,r,True)
    aa,ab,bb=H.h
    cross=max(abs(ab.a),abs(ab.b))
    print('Hessian enclosure:',H.h)
    # Negative diagonal + positive determinant.
    assert aa.b<0 and bb.b<0 and aa.b*bb.b>cross*cross
    print('strict concavity certified')

def localize(lo,hi):
    best=gain(F(14359,40000),F(14359,40000));todo=[(F(0),F(0),F(1))];excluded=kept=visited=0
    # Cover the entire quadrant angle domain, not merely a straddling subset.
    while todo:
        x,y,h=todo.pop();visited+=1
        # Label ordering theta<=phi is equivalent to p+r+p*r<=1.
        if x+y+x*y>1:
            excluded+=1;continue
        if x>=lo and y>=lo and x+h<=hi and y+h<=hi:
            kept+=1;continue
        v=gain(x+h/2,y+h/2)
        if v+F(5,16)*h*h<best:
            excluded+=1;continue
        assert h>F(1,10**9),('localization failed',x,y,h)
        h/=2
        for dx,dy in ((0,0),(0,h),(h,0),(h,h)):
            xx=x+dx;yy=y+dy
            if xx<=yy:todo.append((xx,yy,h))
    print('localization passed:',visited,'boxes,',excluded,'excluded,',kept,'contained')

if __name__=='__main__':
    lo=F(3589,10000); hi=F(3591,10000)
    check_hessian(lo,hi)
    localize(lo,hi)
    p=sp.symbols('p');r=p
    Q=sp.factor(expr(p,r))
    expected=-4*p**3*(p-1)**3*(p**4-8*p**3-6*p*p+8*p+1)/(3*(p+1)*(p*p-2*p-1)**4)
    assert sp.factor(Q-expected)==0
    poly=p**8-6*p**7+22*p**6+110*p**5+76*p**4-114*p**3-70*p*p+26*p+3
    assert sp.factor(sp.diff(Q,p)+4*p*p*(p-1)**2*poly/(3*(p+1)**2*(p*p-2*p-1)**5))==0
    assert sp.Poly(poly,p).count_roots(sp.Rational(lo.numerator,lo.denominator),sp.Rational(hi.numerator,hi.denominator))==1
    # Check rational formula matches full piecewise integration on some interior rational points (sanity only).
    for pp,rr in [(lo,lo),(lo,hi),(hi,hi),(F(14359,40000),F(359,1000))]:
        assert expr(pp,rr)==gain(pp,rr)
    print('isolated polynomial root and symmetric formula PASS')
