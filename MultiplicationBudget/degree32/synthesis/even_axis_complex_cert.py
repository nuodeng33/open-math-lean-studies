"""Verify the complex angle boxes using Gaussian integers and integer matrix products."""
import gzip
import json
from pathlib import Path
from flint import acb, acb_mat, arb, ctx, fmpq, fmpz_mat
from even_axis_real_cert import system

COORD_BITS=192
INVERSE_BITS=128
RADIUS_BITS=112
DATA=Path(__file__).with_name("even-axis-complex-centres.json.gz")


def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c


def norm(x):
    return abs(x[0])+abs(x[1])


class Equations:
    def __init__(self):
        rows,jac,guards=system()
        allp=rows+[h for line in jac for h in line]+guards
        self.den=max(int(v.denominator) for h in allp for _,v in h)
        self.degree=max(sum(m) for h in allp for m,_ in h)
        self.scale=self.den << (COORD_BITS*self.degree)
        def terms(h):
            out=[]
            for m,v in h:
                assert self.den%int(v.denominator)==0
                coeff=int(v*self.den) << ((self.degree-sum(m))*COORD_BITS)
                out.append((tuple((i,k) for i,k in enumerate(m) if k),coeff))
            return out
        self.terms=[terms(h) for h in allp]
        def growth(h,d):
            out=[0]*(self.degree+1)
            for m,c in h:
                j=sum(m)
                if j>=d:
                    factor=j if d==1 else j*(j-1)
                    out[j-d]+=abs(int(c*self.den))*factor
            return out
        self.hess=[growth(h,2) for h in rows]
        self.grad=[growth(h,1) for h in guards]

    def eval(self,point):
        powers=[]
        for x in point:
            vv=[(1,0)]
            for _ in range(self.degree):vv.append(mul(vv[-1],x))
            powers.append(vv)
        monomials={(): (1,0)}
        def mon(m):
            if m not in monomials:
                i,k=m[-1]
                monomials[m]=mul(mon(m[:-1]),powers[i][k])
            return monomials[m]
        values=[]
        for h in self.terms:
            a=b=0
            for m,co in h:
                x,y=mon(m);a+=co*x;b+=co*y
            values.append((a,b))
        return values

    def verify_point(self,point):
        values=self.eval(point)
        F=values[:10];J=values[10:110];guards=values[110:]
        def interval(z):
            return acb(arb(fmpq(z[0],self.scale)),arb(fmpq(z[1],self.scale)))
        guessed=acb_mat([[interval(J[i*10+j]) for j in range(10)] for i in range(10)]).inv()
        bscale=1<<INVERSE_BITS
        def dyad(h):
            return int((h.mid()*bscale).floor().unique_fmpz())
        B=[(dyad(guessed[i,j].real),dyad(guessed[i,j].imag)) for i in range(10) for j in range(10)]
        def mat(x,k,n,l):
            return fmpz_mat(n,l,[v[k] for v in x])
        br,bi=(mat(B,k,10,10) for k in (0,1));jr,ji=(mat(J,k,10,10) for k in (0,1))
        fr,fi=(mat(F,k,10,1) for k in (0,1))
        op=max(sum(norm(q) for q in B[i*10:i*10+10]) for i in range(10))
        real,imag=br*jr-bi*ji,br*ji+bi*jr
        matrix_scale=bscale*self.scale
        lin=max(sum(abs(int(real[i,j])-int(i==j)*matrix_scale)+abs(int(imag[i,j]))
                    for j in range(10)) for i in range(10))
        yr,yi=br*fr-bi*fi,br*fi+bi*fr
        step=max(abs(int(yr[i,0]))+abs(int(yi[i,0])) for i in range(10))
        M=2+(max(norm(x) for x in point)>>COORD_BITS)
        def at(a):return sum(v*M**i for i,v in enumerate(a))
        hess=max(at(a) for a in self.hess)
        radius_inv=1<<RADIUS_BITS
        # L = ||I-BJ(center)|| + ||B|| HessianBound * r.
        den=matrix_scale*self.den*radius_inv
        contraction=lin*self.den*radius_inv+op*hess*self.scale
        assert contraction < den
        assert step*self.den*radius_inv**2 + contraction < den
        for y,g in zip(guards,self.grad):
            assert norm(y)*self.den*radius_inv > self.scale*at(g)


def verify():
    ctx.prec=320
    with gzip.open(DATA,"rt",encoding="ascii") as stream:
        points=json.load(stream)
    assert len(points)==278 and all(len(p)==10 for p in points)
    radius=1<<(COORD_BITS-RADIUS_BITS)
    for i,p in enumerate(points):
        assert max(abs(y) for x,y in p)>radius
        for j,q in enumerate(points[:i+1]):
            if i>j:
                assert max(abs(x-u)+abs(y-v) for (x,y),(u,v) in zip(p,q))>2*radius
            assert max(abs(x-u)+abs(y+v) for (x,y),(u,v) in zip(p,q))>2*radius
    equations=Equations()
    for point in points:equations.verify_point(point)
    print("278 disjoint nonreal conjugate pairs, all ten Jacobian and three guard checks passed in Gaussian integers.")


if __name__=="__main__":
    verify()
