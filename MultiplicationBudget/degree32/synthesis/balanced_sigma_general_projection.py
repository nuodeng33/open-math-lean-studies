"""Necessary eliminants for the two moving gaps on the sigma-zero unit chart."""
from itertools import combinations
from flint import nmod_mpoly_ctx,nmod_poly,fmpq_mpoly_ctx,fmpq_poly
from balanced_unit_sigma_axes import axes


def projections(p,bvalue=None,verbose=False,first_only=False,element=False):
    C,eq,phi,rows,mix,cross=axes(None)
    names=("q","s","u","b","a","x")
    R=fmpq_mpoly_ctx.get(names) if p is None else nmod_mpoly_ctx.get(names,p)
    q,s,u,b,a,x=R.gens(); zero=R.constant(0);one=R.constant(1)
    def cv(f):
        h=R.from_dict({(e[0],e[3],e[4],e[2],e[5],e[6]):(c if p is None else int(c.numerator)*pow(int(c.denominator),-1,p)%p) for e,c in f.to_dict().items()})
        return h if bvalue is None else h.subs({3:bvalue})
    eq=cv(eq);phi=cv(phi);phi=phi/phi.leading_coefficient()
    B=-eq.subs({0:0})
    def norm(f):return ((f%eq)%phi)
    def unitstrip(f):
        # q divides its reduced pair precisely when its constant part can
        # be divided by q虏 as a polynomial. Removing fewer factors is harmless.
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
    def mat(i,j):
        return coef(norm(B*s**j),1,i)
    matQ=[[mat(i,j) for j in range(3)] for i in range(3)]
    detQ=det(matQ)
    adj=[[(-1)**(i+j)*det([[matQ[k][l] for l in range(3) if l!=i] for k in range(3) if k!=j])
          for j in range(3)] for i in range(3)]
    def stripq(f):
        if not f:return f
        f=norm(f)
        for _ in range(160):
            v=f.subs({0:0})
            vec=[coef(v,1,i) for i in range(3)]
            ns=[sum((x*y for x,y in zip(row,vec)),zero) for row in adj]
            divs=[divmod(c,detQ) for c in ns]
            if any(r for _,r in divs):break
            h=sum((c*s**i for i,(c,r) in enumerate(divs)),zero)
            new=norm(f.derivative(0)+q*h)
            assert norm(q*new)==f
            f=new
        else:raise AssertionError("Unexpected q-adic order")
        return f
    def resx(f,g):
        n,m=f.degrees()[5],g.degrees()[5]
        cs=[coef(f,5,i) for i in range(n+1)]
        ds=[coef(g,5,i) for i in range(m+1)]
        mat=[[zero]*(n+m) for _ in range(n+m)]
        for i in range(m):mat[i][i:i+n+1]=cs
        for i in range(n):mat[m+i][i:i+m+1]=ds
        return det(mat)
    def normb(f):
        if bvalue is None and verbose: print('normb',f.degrees(),len(f.to_dict()),flush=True)
        g=norm(coef(f,0,0)**2-B*coef(f,0,1)**2)
        p1=phi.resultant(g,1)
        if bvalue is None:return p1
        D=p1.to_dict()
        coeff=[D.get((0,0,k,0,0,0),0) for k in range(p1.degrees()[2]+1)]
        return fmpq_poly(coeff) if p is None else nmod_poly(list(map(int,coeff)),p)
    rr=[stripq(unitstrip(cv(f))) for f in rows]
    combined=stripq(unitstrip(cv(mix)));cross=stripq(unitstrip(cv(cross)))
    gcd=None
    checked=[]
    for mu in (0,1):
        lin=norm(cross+mu*combined)
        den=lin.derivative(4)
        assert den.degrees()[5]<=1 and lin.degrees()[4]==1
        num=-lin.subs({4:0})
        out=[]
        testrows=[combined,rr[0]] if first_only or element or mu==1 else [combined,rr[0],rr[3]]
        for f in testrows:
            d=f.degrees()[4]
            h=zero
            for i in range(d+1):
                h+=norm(coef(f,4,i)*norm(num**i)*norm(den**(d-i)))
            out.append(stripq(h))
            if bvalue is None and verbose: print('row',d,out[-1].degrees(),len(out[-1].to_dict()),flush=True)
        for idx,h in enumerate(out[1:]):
            ff=stripq(resx(out[0],h))
            if element:return R,eq,phi,ff
            n=normb(ff)
            if first_only:return n
            gcd=n.gcd(gcd) if gcd is not None else n
            if bvalue is not None:
                checked.append((n.degree(),gcd.degree()))
            if verbose:print(mu,idx,n.degrees() if bvalue is None else n.degree(),gcd.degrees() if bvalue is None else gcd.degree(),flush=True)
        if verbose: print("chart",mu,"gcd",gcd.degrees() if bvalue is None else gcd.degree(),flush=True)
    if bvalue == 2 and p in (None,65521):
        assert checked == [(518,518),(738,156),(614,0)]
    return gcd


if __name__ == "__main__":
    for characteristic in (None,65521):
        f=projections(characteristic,2)
        assert f.degree()==0
    print("b=2 over Q and F_65521: projection degrees 518,738,614; cumulative gcd degrees 518,156,0.")
