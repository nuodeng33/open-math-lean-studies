"""Certify a bound on Cramer cofactors at all poles of the horizontal curve."""
from fractions import Fraction
from flint import fmpq_mpoly_ctx
from even_axis_first import first


def minors(R,mat):
    one=R.constant(1)
    out=[]
    for col in range(5):
        a=[r[:col]+r[col+1:] for r in mat]
        last=one
        for k in range(3):
            pivot=a[k][k]
            for i in range(k+1,4):
                for j in range(k+1,4):
                    z=a[i][j]*pivot-a[i][k]*a[k][j]
                    a[i][j],rem=divmod(z,last)
                    assert not rem
            last=pivot
        out.append((-1)**col*a[-1][-1])
    return out


def weight(p,slope):
    return max(Fraction(int(k[2]))+slope*int(k[3]) for k in p.to_dict())


def main():
    R,f,g,_,M=first()
    ar,br,cr,vr,tr=R.gens()
    ft=f.derivative(4);num=-f.subs({4:0})
    def transform(p):
        terms=p.to_dict()
        return sum((R.from_dict({k[:4]+(0,):coef for k,coef in terms.items() if k[4]==j})
                    *num**j*ft**(4-j) for j in range(5)),R.constant(0))
    cof=[transform(m) for m in minors(R,M[:4])]
    h=f.resultant(g,4)
    ab=fmpq_mpoly_ctx.get(("a","b"));a,b=ab.gens()
    def jet(p,n):
        terms=p.to_dict()
        d={}
        for (i,j,k,l,t),coef in terms.items():
            if k+2*l==n:
                d.setdefault(l,{})[i,j]=coef
        return {int(l):ab.from_dict(x) for l,x in d.items()}
    def evaluate(cs,x,y,degree):
        return sum((coef*x**l*y**(degree-l) for l,coef in cs.items()),ab.constant(0))
    h0=jet(h,28);h1=jet(h,27)
    assert set(h0)=={13,14}
    beta,den=-h0[13],h0[14]
    gg=beta.gcd(den);beta,den=beta//gg,den//gg
    # The nonzero first root is beta/den. If z=1/c, then v/c² =
    # beta/den - z*H1(beta/den)/H0'(beta/den) + O(z²).
    H1=evaluate(h1,beta,den,14)
    H0d=evaluate({l-1:l*p for l,p in h0.items()},beta,den,13)*den
    for p in [cof[i] for i in (0,1,2,4)]:
        # Stop before the unused constant odd coefficient (index 3).
        assert weight(p,Fraction(8,5))<=18 and weight(p,1)<=14
        assert weight(p.compose(ar,br,cr,vr+(-3*cr/2),tr),0)<=13
        # The -3/2 root has a bounded second coefficient (simple slope-one root).
        shifted=p.compose(ar,br,cr,vr-cr/6,tr)
        assert weight(shifted,Fraction(1,2))<=Fraction(25,2) and weight(shifted,0)<=12
        assert weight(p,2)<=22
        P0,P1=jet(p,22),jet(p,21)
        assert not evaluate(P0,beta,den,11)
        p1=evaluate(P1,beta,den,11)
        p0d=evaluate({l-1:l*t for l,t in P0.items() if l},beta,den,10)*den
        assert p1*H0d==p0d*H1
    print("Cramer bounds verified on the simple large root, five fractional roots, four simple slope-one roots, and four translated roots.")


if __name__=="__main__":
    main()
