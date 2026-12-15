"""Finite algebra for MEAN-345.md. Requires python-flint and SymPy.

Build all rows from the two squares and work over QQ throughout.
Order tests refer to polynomial coefficients, not numerical substitutions.
"""
from flint import fmpq_mpoly_ctx
import sympy as sp

if not __debug__:
    raise RuntimeError("Use without -O")

names = "a b c k m l v g".split()+["s%d"%j for j in range(15)]+[
    "r%d"%j for j in range(3,16) if j != 4]
ctx = fmpq_mpoly_ctx.get(tuple(names))
var = dict(zip(names, ctx.gens()))
a,b,c,k,m,l,v,gamma = ctx.gens()[:8]
one = ctx.constant(1)
S = {j:var["s%d"%j] for j in range(15)}
S[16] = one
R = {j:var["r%d"%j] for j in range(3,16) if j != 4}
x,y,z = S[14],S[13],S[11]
d,f = x-a,y-b
h = z-a*f-b*d
A,B,C = x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b
U = {8:one,6:A,5:B,4:2*c+d*d-S[12]-x*A,3:C,2:m,1:l,0:v}
T = {12:one,10:d,9:f,8:c,7:h}


def coeff(P,Q,n):
    return sum(P[j]*Q.get(n-j,0) for j in P)


def residual(n):
    return coeff(S,U,n)+k*coeff(U,U,n)/4-coeff(T,T,n)-R.get(n,0)


for j in (24,23,22,21,20,19):
    assert residual(j)==0
for j in range(6,-1,-1):
    T[j] = residual(j+12)/2
    assert residual(j+12)==0

mu = S[12]-a*d
H6,H5 = S[10]-b*f-d*mu,S[9]-a*h-f*mu
H3 = S[7]-h*mu-a*H5-b*H6
u,w,h3 = [T[j]-pre-c*d0 for j,pre,d0 in [(6,H6,A),(5,H5,B),(3,H3,C)]]
Z = c-mu+gamma
e = residual(8)
high = [residual(j) for j in (11,10,9,7)]
flag = (h3-(y-3*b)*u-(x-3*a)*w)*Z-2*u*w
low = [(residual(j)-e*d0)*Z-e*v0 for j,d0,v0 in [(6,A,u),(5,B,w),(3,C,h3)]]
eqs = high+[flag]+low
deg = [1]*4+[0]+[2]*3
assert all(p.degrees()[3] <= j for p,j in zip(eqs,deg))

syms = dict(zip(names,sp.symbols(" ".join(names))))
aa,bb,cc,kk,mm,ll,xx,yy,zz = [syms[u] for u in "a b c k m l s14 s13 s11".split()]


def part(p,weights,order):
    """Extract a weighted part, with every unlisted variable of weight 0."""
    wts = [weights.get(n,0) for n in names]
    cs = {mon:val for mon,val in p.to_dict().items() if
          sum(x*y for x,y in zip(mon,wts))==order}
    return sp.sympify(str(ctx.from_dict(cs)).replace("^","**"),locals=syms)


def canon(p, values):
    return [sp.expand(f.subs(values)) for f in p]


def infinity(p):
    return [sp.expand(f).coeff(kk,j) for f,j in zip(p,deg)]


def unit(p, *args):
    assert sp.groebner(p, *args, order="grevlex",domain=sp.QQ).contains(sp.Integer(1))


base = dict.fromkeys(names[4:], 1)
head = [part(p,base,0) for p in eqs]
unit(canon(head[:4],{bb:1}),aa,cc,kk)
unit(canon(infinity(head)[:4],{bb:1}),aa,cc)
print("The scaled linear quartic coefficient tends to zero.")
# Divide the odd rows by b when |b| dominates |rho|^3.
odd = [0,2,3,4,6,7]
lin = [f.coeff(bb,1) if i in odd else f.coeff(bb,0) for i,f in enumerate(head)]
unit(canon(lin[:4],{aa:1}),cc,kk)
unit(canon(infinity(lin)[:4],{aa:1}),cc)
unit(canon([lin[2],lin[6]],{aa:0,cc:1}),kk)
assert infinity(lin)[2].subs({aa:0,cc:1})!=0
print("No odd row with unbounded raw b survives.")
# In the c chart, once b is bounded the first order in a must also vanish.
for letter,i,j in [(aa,1,5),(bb,2,6)]:
    first = [sp.diff(p,letter).subs({aa:0,bb:0,cc:1}) for p in head]
    unit([first[i],first[j]],kk)
    assert first[i].coeff(kk,1)!=0

def extract(w, required):
    for f,i in zip(eqs,required):
        assert all(part(f,w,j)==0 for j in range(i))
    return [part(f,w,j) for f,j in zip(eqs,required)]


# Weight R_i/k by 20-i; residual inputs r_i are o of this.
common = {"b":3,"m":2,"l":3,"v":4}
common.update({"s%d"%j:16-j for j in range(15)})
common.update({"r%d"%j:20-j for j in range(3,16) if j!=4})
raw_zero = {syms[name]:0 for name in names if name.startswith("r")}
aa_rows = extract(dict(common,g=2),[3,0,3,3,3,0,3,3])
AA = canon(aa_rows, {**raw_zero,aa:1,yy:1})
subsystem = AA[:4]+[AA[5]]
gb = sp.groebner(subsystem,bb,ll,kk,cc,order="lex",domain=sp.QQ)
assert all(gb.contains(h) for h in (cc,kk,4*bb+ll-1))
unit(infinity(AA)[:4]+[infinity(AA)[5]],bb,ll,cc)
print("a=1 gives c=k=0, or no solution at infinite k.")

cc_rows = extract(dict(common,g=4,a=2),[5,2,3,5,5,2,3,5])
CC = canon(cc_rows,{**raw_zero,cc:1,xx:1,yy:1})
for rows in (CC,infinity(CC)):
    gb = sp.groebner(rows,aa,bb,mm,ll,zz,kk,order="lex",domain=sp.QQ)
    assert gb.contains(4*zz-3)
print("c=1 forces 4z=3xy even at infinite k.")

# Verify the special coefficient needed for the last comparison.
# T0,...,T6 all vanish at the degenerate normalized head.
trivial = {aa:1,bb:0,cc:0,kk:0}
assert all(part(T[j],base,0).subs(trivial)==0 for j in range(7))
assert part(u,base,0).subs(trivial)==-1 and part(Z,base,0).subs(trivial)==-1
print("Backward triangular origin checked.")
