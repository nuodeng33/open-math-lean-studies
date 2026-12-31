from itertools import combinations,permutations
from collections import Counter
C=((1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,0,-1),(0,1,-1))
P=list(combinations(range(4),2))
def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
def det(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def term(o):
    T=[P[i] for i in o]
    c=sign(o)*sign(sum(T,()))
    for i in range(4):
        c*=det([u for p,u in zip(T,C) if i in p])
    return c
res=Counter(term(o) for o in permutations(range(6)))
tot=sum(k*v for k,v in res.items())
print(res,tot)
assert res==Counter({0:360,-1:360}) and tot==-360
a=(2,4,8,16,32,64,128,10922)
assert sum(a)%2==0 and len(set(a))==8
assert a[-1]>sum(a[:-1])
assert sum(x*x for x in a)+1==10923**2
print("orthogonal-complement test",10923**2)
