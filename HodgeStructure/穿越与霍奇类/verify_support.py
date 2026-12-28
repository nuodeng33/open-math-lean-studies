"""Reproduce the projection-support lower bounds in Note 105."""
from functools import lru_cache
from math import factorial,comb
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")
assert 1 + sum((22-2*d)*3**d*comb(7,d) for d in range(1,8)) == 188395
T = Fraction(0)
for d in range(10,0,-1):
    t=21-2*d
    T=min((t+1 if u==1 else u+1 if t==1 else 8 if t==u==3 else t*u)
        + T * max(t-u,0)/(d+1) for u in range(1,d+1))
assert 1+21*T == 465118
print("First two bounds",188395,1+21*T)
INF = 10**40
W = {}
for d in range(10, 0, -1):
    q = 21 - 2*d
    for u in range(1, d+1):
        basic = (q+1 if u == 1 else u+1 if q == 1 else
                 8 if q == u == 3 else q*u)
        for a in range(max(0, u-q), 2*u+1):
            s, f = 2*u-a, q-u+a
            b = max(0, u-a)
            rows = max(basic, 2**b + (q-b)*2**max(b-1, 0))
            own = rows * (factorial(10)//factorial(d))
            if d == 10:
                W[d,u,a] = own if f == 0 else INF
                continue
            best = INF
            for P in range(min(a, f//2)+1):
                A = a-P
                options = []
                for l in range(1, min(f, 2*P+1, u+1)+1):
                    h = l//2
                    for mu in range(s+1):
                        v = u+2-l-mu
                        if v < 1 or mu+2*(l-1)-h > A+2:
                            continue
                        t = a+2-2*(l-1)-mu
                        lo = max(0, v-(q-2), t-(f-l))
                        hi = min(2*v, t)
                        price = min((W[d+1,v,y] for y in range(lo,hi+1)),
                                    default=INF)
                        if price < INF:
                            options.append((l,h,(l-h)*mu,l*price))

                @lru_cache(None)
                def cost(n,p,budget):
                    if not n:
                        return 0 if p == 0 else INF
                    if n < 2*p:
                        return INF
                    return min((price+cost(n-l,p-h,budget-w)
                                for l,h,w,price in options
                                if l <= n and h <= p and w <= budget),
                               default=INF)

                best = min(best, cost(f,P,s*(A+1)))
                cost.cache_clear()
            W[d,u,a] = min(INF, own+best)

out = 1+Fraction(21*min(W[1,1,a] for a in range(3)),factorial(10))
print(out, -(-out.numerator//out.denominator))

assert out==Fraction(25958171,32)
# Rational recurrence. Enumerate successor types first and join them by
# forward knapsacks; no parameter may occur with contradictory incidence.
Y={}
for d in reversed(range(1,11)):
    t=21-2*d
    for u in range(1,d+1):
        for s in range(min(2*u,t+u)+1):
            f=t+u-s
            a=2*u-s
            h=max(0,s-u)
            trivial=max(t*u,1+max(t,u)) if (t,u)!=(3,3) else 8
            base=max(trivial,2**h+(t-h)*2**max(h-1,0))
            solutions=[]
            if not f:solutions=[Fraction(0)]
            if f and t>=3:
                for pairs in range(min(f//2,a)+1):
                    rem=a-pairs
                    opts={}
                    for l in range(1,f+1):
                        for v in range(1,d+2):
                            z=u+2-l-v
                            if not (0<=z<=s):continue
                            if 2*v<s-z+pairs-l//2:continue
                            for moved in range(f-l+1):
                                snew=s-z+moved
                                score=Y.get((d+1,v,snew))
                                if score is None:continue
                                key=(l,l//2,(l-l//2)*z)
                                opts[key]=min(opts.get(key,l*score),l*score)
                    cap=s*(rem+1)
                    vals=[{} for _ in range(f+1)]
                    vals[0][(0,0)]=Fraction(0)
                    for n in range(f):
                        for (used,budget),c0 in vals[n].items():
                            for (l,g,z),v in opts.items():
                                if n+l>f or used+g>pairs or budget+z>cap:continue
                                k2=(used+g,budget+z)
                                sub=vals[n+l]
                                sub[k2]=min(c0+v,sub.get(k2,c0+v))
                    solutions.extend(c for (p,_),c in vals[f].items() if p==pairs)
            w=W[d,u,a]
            if solutions:
                ans=base+min(solutions)/(d+1)
                Y[d,u,s]=ans
                assert ans*factorial(10)/factorial(d)==w, (d,u,a,ans,w)
            else: assert w==INF
assert 1+21*min(Y[1,1,s] for s in (0,1,2))==out
print("All",len(W),"states cross-checked;",len(Y),"admissible in the recurrence. PASS")
