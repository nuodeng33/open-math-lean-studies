#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d mf293-exact.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
sed '/^from math import prod/,$d' "$name.py" > charzero.py
cat >>charzero.py <<'PY'
import json
from itertools import combinations
Q4=Poly(54*r**4+261*r**3-489*r**2+135*r+31,r,domain=QQ)
def bco(F,i):
    return Poly(sum(c*r**j for (k,j),c in F.terms() if k==F.degree(b)-i),r,domain=QQ)
Fs=[Zn,Wn,T]
L=[bco(F,0) for F in Fs]
N=[bco(F,1) for F in Fs]
assert all(f.rem(Q4**2).is_zero for f in L)
P=[f.diff().diff().mul_ground(Q(1,2)).rem(Q4) for f in L]
S=[f.rem(Q4) for f in N]
D={str((i,j)): (P[i]*S[j]-P[j]*S[i]).rem(Q4) for i,j in combinations(range(3),2)}
p0=10009
def red(f):
    return Poly.from_dict({u:int(c.numerator)*pow(int(c.denominator),-1,p0)%p0 for u,c in f.terms()},r,modulus=p0)
print('289 first tangent jet along the quartic, zero flags',[(a.is_zero,b.is_zero) for a,b in zip(P,S)],flush=True)
for i,f0 in D.items():print('289 jet determinant',i,'over Q',f0.as_expr(),'gcd in GF(10009)',red(f0).gcd(red(Q4)).as_expr(),flush=True)
def dump(f):return [str(c) for c in f.all_coeffs()]
Path('mf293-quartic-jets.json').write_text(json.dumps({'q':dump(Q4),
    'equations':[[dump(bco(F,j)) for j in range(12)] for F in Fs+[guard]],
    'determinants':{k:dump(v) for k,v in D.items()} }))
from math import prod
from sympy import isprime
p0=10111
assert isprime(p0)
def columns(F):
    coll=[[0]*(F.degree(r)+1) for i in range(F.degree(b)+1)]
    for (i,j),c in F.terms():
        coll[i][j]=int(c.numerator)*pow(int(c.denominator),-1,p0)%p0
    return coll
def ev(f,x):
    u=0
    for c in reversed(f): u=(u*x+c)%p0
    return u
def res(a,b):
    h=1
    if len(a)<len(b):
        if (len(a)-1)*(len(b)-1)%2: h=-h
        a,b=b,a
    while len(b)>1:
        n,m=len(a)-1,len(b)-1
        if n*m%2: h=-h
        v=pow(b[-1],-1,p0)
        a=a.copy()
        for i in range(n-m,-1,-1):
            t=a[i+m]*v%p0
            if t:
                for j in range(m): a[i+j]=(a[i+j]-t*b[j])%p0
        a=a[:m]
        while a and a[-1]==0:a.pop()
        if not a:return 0
        h=h*pow(b[-1],n-len(a)+1,p0)%p0
        a,b=b,a
    return h*pow(b[0],len(a)-1,p0)%p0
def project(F,G):
    cf,cg=columns(F),columns(G)
    B=F.degree(b)*G.degree(r)+G.degree(b)*F.degree(r)
    assert B+len(cf[0])+len(cg[0])+10<p0
    pol=[0]; base=[1]; used=0; tested=0
    for x in range(p0):
        if not ev(cf[-1],x) or not ev(cg[-1],x):continue
        z=res([ev(c,x) for c in cf],[ev(c,x) for c in cg])
        if used>=B+1:
            assert ev(pol,x)==z
            tested+=1
            if tested==8: break
            continue
        w=(z-ev(pol,x))*pow(ev(base,x),-1,p0)%p0
        if len(pol)<len(base):pol.append(0)
        for i,e in enumerate(base):pol[i]=(pol[i]+w*e)%p0
        base=[(-x*base[0])%p0]+[(base[i-1]-x*base[i])%p0 for i in range(1,len(base))]+[1]
        used+=1
    assert used==B+1 and tested==8
    R=Poly.from_list(pol[::-1],r,modulus=p0)
    print('284 modular projection: interpolation bound',B,'degree',R.degree(),flush=True)
    return R
import json
from random import Random
rng=Random(50291)
for name, F in [('z',Zn),('w',Wn),('h17',T),('guard',guard)]:
    Path('mf293-input-'+name+'.json').write_text(json.dumps(columns(F)))
for count in range(30):
    a=[rng.randrange(1,p0) for _ in range(1+count%6)]
    bb=[rng.randrange(1,p0) for _ in range(1+count%5)]
    n,m=len(a)-1,len(bb)-1
    mat=[([0]*i+a[::-1]+[0]*(m-1-i)) for i in range(m)]+[([0]*i+bb[::-1]+[0]*(n-1-i)) for i in range(n)]
    assert res(a,bb)==int(Matrix(mat).det())%p0
u,v=project(Zn,Wn),project(Zn,T)
g=u.gcd(v)
G=project(Zn,guard)
def lcb(F):
    return Poly.from_dict({(jj,):int(c.numerator)*pow(int(c.denominator),-1,p0)%p0 for (i,jj),c in F.terms() if i==F.degree(b)},r,modulus=p0)
lg=lcb(Zn)*lcb(Wn)*lcb(T)*lcb(guard)
s=lg*G
new=g
while (d0:=new.gcd(s)).degree()>0: new=new.exquo(d0)
# This only identifies candidate supports, NOT their actual guarded fiber components.
print('285 projected gcd degree',g.degree(),'after removing guard or leading supports',new.degree(),flush=True)
print('285 surviving degrees',[(h.degree(),e) for h,e in new.factor_list()[1]],flush=True)
Path('mf293-projection-guard-data.json').write_text(json.dumps({s:[int(c) for c in f.all_coeffs()] for s,f in [('zw',u),('zt',v),('gcd',g),('zguard',G),('leading',lg),('remainder',new)]}))

PY
timeout 430 nice -n 19 python -u charzero.py
cmp "$r/outer-beta3-high-q-a1-guard-blowup-10111.json" mf293-quartic-jets.json
python "$r/outer-beta3-high-q-a1-guard-blowup-10111.py"
sed -e 's@/tmp/mf285-@mf293-@g' -e 's/10009/10111/g' "$r/outer-beta3-high-a1-q-nonzero-affine-mod10009-fibers.py" > fiber.py
python -u fiber.py
