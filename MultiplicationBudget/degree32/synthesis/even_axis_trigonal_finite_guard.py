from functools import reduce
from itertools import permutations
from flint import fmpq, nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from even_axis_trigonal import rows,cleared


def axial_source():
    ring,_,raw=rows()
    v,c,b,a,t,e,l,_,h,s,k,_=ring.gens()
    coords=list(ring.gens());coords[9]=-2*a+fmpq(3,4)
    original=[g.compose(*coords) for g in raw]
    f=original[:]
    gamma=24*b-24*a-1
    for i,j in ((1,10),(7,6)):
        d=f[i].derivative(j);n=-f[i].subs({j:0})
        f=[cleared(q,j,n,d) for q in f]
        for r,q in enumerate(f):
            while q and not q%gamma:q//=gamma
            f[r]=q
    relation=f[8].derivative(5)*f[9]-f[9].derivative(5)*f[8]
    fac=relation.factor()[1]
    assert len(fac)==2
    curve=next(q for q,e in fac if q.degrees()[2:4]==(7,8) and e==1)
    assert not relation%(curve*gamma)
    return original,f,curve


def planes(f):
    guards=[]
    for i,j in ((8,5),(2,8),(0,4)):
        d=f[i].derivative(j);n=-f[i].subs({j:0})
        common=d.gcd(n);d//=common;n//=common
        guards.append((d,n))
        if j==4:
            before=f[:]
        f=[cleared(q,j,n,d) for q in f]
    return f,guards,before


def univariate(f,j,p):
    coeff=[0]*(int(f.degrees()[j])+1)
    for m,v in f.to_dict().items():
        assert all(not n for i,n in enumerate(m) if i!=j)
        coeff[int(m[j])]=int(v)
    return nmod_poly(coeff,p)


def verify():
    src,base,curve=axial_source()
    general,guards,before=planes(base[:])
    degrees=[]
    for f in general[3:5]:
        degrees.append([max(m[0] for m in f.to_dict() if m[1]==j) for j in range(4)])
    assert degrees==[[4,3,2,1],[4,3,3,2]]
    weights=[]
    for perm in permutations(range(6)):
        terms=[]
        for i,j in enumerate(perm):
            k=j-i if i<3 else j-i+3
            if not 0<=k<4:break
            terms.append(degrees[i>=3][k])
        if len(terms)==6:weights.append(sum(terms))
    assert max(weights)==18
    d,n=guards[-1]
    assert d.degrees()[0:2]==(1,1) and n.degrees()[0:2]==(2,3)
    assert d.resultant(n,1).degrees()[0]==3
    p=65521;K0=nmod_mpoly_ctx.get(curve.context().names(),p)
    def cv(q):
        q=q.subs({3:51,2:48609})
        return K0.from_dict({m:int(v.numerator)*pow(int(v.denominator),-1,p)%p for m,v in q.to_dict().items()})
    assert not cv(curve) and cv(curve.derivative(2))
    f,guards,unreduced=planes([cv(r) for r in base])
    (de,ne),(dh,nh),(dt,nt)=guards
    assert de.is_constant() and de
    assert dh.gcd(nh).is_constant()
    union=f[3].resultant(f[4],1)
    ghost=dt.resultant(nt,1)
    assert union.degrees()[0]==18 and union.gcd(union.derivative(0)).is_constant()
    assert ghost.degrees()[0]==3 and not union%ghost
    good=union//ghost
    assert good.gcd(dh).is_constant() and good.gcd(f[3].resultant(dt,1)).is_constant()
    # At dt=0 and nt=0 the two remaining affine t-equations have
    # incompatible values. This also excludes the entire free t-line.
    den=dt.derivative(1);num=-dt.subs({1:0})
    compat=unreduced[3].derivative(4)*unreduced[4]-unreduced[4].derivative(4)*unreduced[3]
    assert ghost.gcd(cleared(compat,1,num,den)).is_constant()
    h=univariate(good,0,p)
    h*=pow(int(h.leading_coefficient()),-1,p)
    assert h.degree()==15 and [(q.degree(),e) for q,e in h.factor()[1]]==[(15,1)]
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in h.coeffs()]),var='v')
    KR=fq_default_poly_ctx(K)
    def pc(q):
        row=[K.zero() for _ in range(int(q.degrees()[1])+1)]
        for m,x in q.to_dict().items():row[m[1]]+=int(x)*K.gen()**int(m[0])
        return KR(row)
    gc=pc(f[3]).gcd(pc(f[4]))
    assert gc.degree()==1
    cval=-gc[0]/gc[1]
    full={0:K.gen(),1:cval,2:K(48609),3:K(51),5:K(int(ne.leading_coefficient()))/K(int(de.leading_coefficient())),9:K(0)}
    def eval_raw(q):
        res=K.zero()
        for mon,x in q.to_dict().items():
            term=K(int(x.numerator))/K(int(x.denominator))
            for i,n in enumerate(mon):
                if n:term*=full[i]**int(n)
            res+=term
        return res
    for i,j in ((1,10),(7,6),(2,8),(0,4)):
        full[j]=K.zero()
        d=eval_raw(src[i].derivative(j));assert not d.is_zero()
        full[j]=-eval_raw(src[i])/d
    assert all(eval_raw(src[i]).is_zero() for i in (0,1,2,3,4,7,8,9))
    ratio=eval_raw(src[5])/eval_raw(src[6])
    assert not ratio.is_zero() and ratio**(p**3)!=ratio and ratio**(p**5)!=ratio
    directions=(0,1,2,4,5,6,8,10)
    cuts=(0,1,2,3,4,7,8,9)
    jac=[[eval_raw(src[i].derivative(j)) for j in directions]+[-eval_raw(src[i].derivative(3))] for i in cuts]
    for i in range(8):
        pivot=next(j for j in range(i,8) if not jac[j][i].is_zero())
        jac[i],jac[pivot]=jac[pivot],jac[i]
        u=jac[i][i]
        jac[i]=[x/u for x in jac[i]]
        for j in range(8):
            if i==j:continue
            u=jac[j][i]
            jac[j]=[y-u*x for y,x in zip(jac[j],jac[i])]
    def tangent(row):
        return eval_raw(src[row].derivative(3))+sum((eval_raw(src[row].derivative(j))*jac[i][-1]
                                                      for i,j in enumerate(directions)),K.zero())
    assert not (tangent(5)-ratio*tangent(6)).is_zero()
    # The divisor belongs to the component dominating (a,b). With a
    # fixed, the relative eight-row Jacobian in the original s chart
    # is nonsingular at the same marked point.
    original_rows=rows()[2]
    full[9]=-2*full[3]+K(3)/K(4)
    original_variables=(0,1,4,5,6,8,9,10)
    projection=[[eval_raw(original_rows[i].derivative(j)) for j in original_variables] for i in cuts]
    for i in range(8):
        pivot=next(j for j in range(i,8) if not projection[j][i].is_zero())
        projection[i],projection[pivot]=projection[pivot],projection[i]
        for j in range(i+1,8):
            m=projection[j][i]/projection[i][i]
            for k in range(i+1,8):
                projection[j][k]-=m*projection[i][k]
    print("Finite H=0: one degree-15 generically simple divisor over the (7,8) curve; the terminal ratio separates its conjugates.")


if __name__=="__main__":
    verify()
