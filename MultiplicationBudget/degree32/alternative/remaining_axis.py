"""Exact specialization to F_p(Y) of the five remaining equations.

This computes actual rational functions, rather than fitting numerical degrees.
The resulting degrees concern the specified specialization, not all fibres.
"""
from argparse import ArgumentParser
from fractions import Fraction
from flint import nmod_poly
from random import Random
from normalize import basis
from six_chart import BASE,BLOCK,CHART,LATE,PIV,WT,det3
from eliminate import inverse_series_chart


P=1009


def poly(x):
    if isinstance(x,nmod_poly):return x
    if isinstance(x,Fraction): x=x.numerator*pow(x.denominator,-1,P)
    return nmod_poly([int(x)%P],P)


class RF:
    def __init__(self,n=0,d=1):
        n,d=poly(n),poly(d)
        if not d:raise ZeroDivisionError
        if not n:self.n,self.d=poly(0),poly(1);return
        if d.degree()>0:
            gcd=n.gcd(d)
            if gcd.degree()>0:n,d=n//gcd,d//gcd
        scale=pow(int(d.leading_coefficient()),-1,P)
        self.n,self.d=n*scale,d*scale
    def __bool__(self):return bool(self.n)
    def __neg__(self):return RF(-self.n,self.d)
    def __add__(self,q):
        if not isinstance(q,RF):q=RF(q)
        return RF(self.n*q.d+q.n*self.d,self.d*q.d)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return -self+q
    def __mul__(self,q):
        if not isinstance(q,RF):q=RF(q)
        return RF(self.n*q.n,self.d*q.d)
    __rmul__=__mul__
    def __truediv__(self,q):
        if not isinstance(q,RF):q=RF(q)
        return RF(self.n*q.d,self.d*q.n)
    def __rtruediv__(self,q):return RF(q)/self


def chart(points,target):
    def layer(stop):
        p=points[:]; e={}
        for d in WT:
            if d>stop:break
            y=inverse_series_chart(CHART,p,d,target)
            if d in PIV:
                j,c=PIV[d];p[j]=-y/c
            else:e[d]=y
        return e
    def solve(j,d):
        r0=layer(d)[d];points[j]=RF(1);delta=layer(d)[d]-r0
        points[j]=-r0/delta
    solve(15,9);solve(4,13)
    dg=(14,15,17);r0=layer(17);rhs=[-r0[d] for d in dg];cols=[]
    for j in BLOCK:
        points[j]=RF(1);r1=layer(17);points[j]=RF(0)
        cols.append([r1[d]-r0[d] for d in dg])
    denom=det3(cols)
    for q,j in enumerate(BLOCK):
        mat=cols[:];mat[q]=rhs;points[j]=det3(mat)/denom
    solve(19,21)
    e=layer(29)
    return [e[d] for d in LATE]


def run(axis):
    rng=Random(0)
    original=[rng.randrange(-8,9) for _ in range(25)];original[0]=0
    target=list(map(RF,reversed(basis(CHART,original)[-1])))
    samples=[]
    for k in range(4):
        pts=[RF(0) for _ in original]
        for j in BASE[:-1]:pts[j]=RF(original[j])
        pts[axis]=RF(nmod_poly([0,1],P));pts[11]=RF(k)
        samples.append(chart(pts,target))
    coefficients=[]
    for a,b,c,d in zip(*samples):
        d3=(d-3*c+3*b-a)/6;d2=(c-2*b+a)/2-3*d3
        coefficients.append([a,b-a-d2-d3,d2,d3])
    system=[coefficients[k][1:] for k in (0,1,3)]
    rhs=[-coefficients[k][0] for k in (0,1,3)]
    den=det3(system)
    vals=[]
    for i in range(3):
        mat=[row[:] for row in system]
        for j in range(3):mat[j][i]=rhs[j]
        vals.append(det3(mat)/den)
    x,y,z=vals
    rem=[y-x*x,z-x*x*x]+[coefficients[k][0]+sum(a*b for a,b in zip(coefficients[k][1:],vals)) for k in (2,4,5)]
    print("axis x"+str(axis),"degrees of residual numerators / denominators",[(f.n.degree(),f.d.degree()) for f in rem])
    g=rem[0].n
    for f in rem[1:]:g=g.gcd(f.n)
    print("specialized common numerator gcd:",g,"known root",original[axis])
    assert g(original[axis])==0


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("axis",nargs="*",type=int,choices=BASE[:-1])
    for a in cli.parse_args().axis:run(a)
