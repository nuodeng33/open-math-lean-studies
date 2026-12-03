"""Finite residue projection of a sigma=0 single-gap branch."""
from itertools import combinations
from flint import fmpq_mpoly_ctx,fmpq_poly
from balanced_unit_sigma_axes import axes


def projections(which):
    C,eq,phi,rows,mix,_=axes(which)
    names=("q","s","b","a","x")
    R=fmpq_mpoly_ctx.get(names)
    q,s,b,a,x=R.gens(); zero=R.constant(0);one=R.constant(1)
    def cv(f):return R.from_dict({(e[0],e[3],e[2],e[5],e[6]):c for e,c in f.to_dict().items()})
    eq=cv(eq);phi=cv(phi);phi=phi/phi.leading_coefficient()
    B=-eq.subs({0:0})
    def norm(f):return ((f%eq)%phi)
    def unitstrip(f):
        # q divides its reduced pair precisely when its constant part can
        # be divided by the polynomial representing q^2. Fewer divisions suffice.
        for _ in range(20):
            z=f.subs({0:0})
            if z%B:break
            f=f.derivative(0)+q*(z//B)
        return norm(f)
    def det(matrix):
        m=len(matrix);terms={0:one}
        for i in range(m):
            nxt={}
            for inds in combinations(range(m),i+1):
                mask=sum(1<<j for j in inds);v=zero
                for k,j in enumerate(inds):
                    old=terms[mask^(1<<j)]
                    if old and matrix[i][j]:
                        entry=norm(old*matrix[i][j])
                        v=v-entry if (i+k)%2 else v+entry
                nxt[mask]=v
            terms=nxt
        return terms[(1<<m)-1]
    def coef(f,k,j):
        return R.from_dict({e[:k]+(0,)+e[k+1:]:v for e,v in f.to_dict().items() if e[k]==j})
    def resx(f,g):
        n,m=f.degrees()[4],g.degrees()[4]
        cs=[coef(f,4,i) for i in range(n+1)]
        ds=[coef(g,4,i) for i in range(m+1)]
        mat=[[zero]*(n+m) for _ in range(n+m)]
        for i in range(m):mat[i][i:i+n+1]=cs
        for i in range(n):mat[m+i][i:i+m+1]=ds
        return det(mat)
    def normb(f):
        g=norm(coef(f,0,0)**2-B*coef(f,0,1)**2)
        p1=phi.resultant(g,1)
        D=p1.to_dict()
        coeff=[D.get((0,0,k,0,0),0) for k in range(p1.degrees()[2]+1)]
        return fmpq_poly(coeff)
    rr=[unitstrip(cv(f)) for f in rows]
    combined=unitstrip(cv(mix))
    if which==5:rr[0],rr[1]=rr[1],rr[0]
    gcd=None
    verified=[]
    for mu in (0,1):
        lin=norm(combined+mu*rr[0])
        den=lin.derivative(3)
        assert den.degrees()[4]==0 and lin.degrees()[3]==1
        num=-lin.subs({3:0})
        out=[]
        for f in rr[:2]+[rr[3]]:
            d=f.degrees()[3]
            h=zero
            for i in range(d+1):
                h+=norm(coef(f,3,i)*norm(num**i)*norm(den**(d-i)))
            out.append(h)
        for idx,h in enumerate(out[1:]):
            n=normb(resx(out[0],h))
            gcd=n.gcd(gcd) if gcd is not None else n
            verified.append((n.degree(),gcd.degree()))

    assert gcd.degree()==0
    return verified


def main():
    assert projections(6)==[(276,276),(396,54),(420,6),(612,0)]
    assert projections(5)==[(250,250),(356,50),(364,6),(527,0)]
    print("Both sigma-zero single-gap charts: four exact rational norms in b have common gcd 1.")


if __name__=="__main__":
    main()
