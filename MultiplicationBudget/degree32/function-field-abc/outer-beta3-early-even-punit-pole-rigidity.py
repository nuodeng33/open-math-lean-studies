"""Use highest exact high slopes to recover the odd profile even at a low rank loss."""
from pathlib import Path
from itertools import combinations
exec(Path(__file__).with_name('outer-beta3-early-even-punit-low-ranks.py').read_text())

def coeff(j, x, y):
    return expand(out[j,(x,y)].subs(p,1))

support={(3,0),(2,0),(1,0),(0,1),(0,0)}
for j in [15,17]:
    assert set(mn for jj,mn in out if jj==j)==support
for j in [19,23]:
    assert set(mn for jj,mn in out if jj==j)=={(1,0),(0,0)}
assert expand(coeff(17,3,0)+8*(8*h-3*U))==0
assert expand(coeff(17,0,1)-3*(-U+2*h+k))==0
assert expand(coeff(15,0,1)-3*(3*U*a-6*a*h+a*k+h*l+v))==0
assert expand(coeff(23,1,0)+10*a*(8*h-3*U))==0
assert expand(coeff(19,1,0).subs({h:3*U/8,k:U/4})-2*(v-U*l/8))==0

def gb1(eqs,variables):
    return list(groebner(eqs,*variables,domain=QQ))==[1]

def maxminors(mat):
    n=mat.cols
    return [expand(mat.extract(rows,range(n)).det(method='domain-ge'))
            for rows in combinations(range(mat.rows),n)]

pure=groebner(list(M[:,2]),b,r,domain=QQ)
assert list(pure)==[b-3*r+2,r*r+2*r-Q(7,3)]
assert Poly(3*r*r+6*r-7,r).is_irreducible
print('260: pure i gives the original intrinsic quadratic 3r^2+6r-7.')

eqs=[e6,e10]
qq={a:0,l:1}
assert gb1([f.subs(qq) for f in eqs]+maxminors(Hmix[:,1:].subs(qq)),(i,b,r))
print('260: q pole, h pinned, remaining low rank is three whenever l is nonzero.')

tt={a:1,l:-2}
trows=[expand(f.subs({k:U-2*h,v:10*a*h-4*U*a}).subs(tt)) for f in lls]
tmat=Matrix(trows).jacobian([h,J0])
assert gb1([f.subs(tt) for f in eqs]+maxminors(tmat),(i,b,r))
print('260: t pole, two high pins, remaining low rank is two whenever a is nonzero.')

assert gb1([g.subs(a,1) for g in [*eqs,*list(Hmix[:,2])]],(i,l,b,r))
print('260: tied pole, three high pins, original low rows uniquely recover J0.')
