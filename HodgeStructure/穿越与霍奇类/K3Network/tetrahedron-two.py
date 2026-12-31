from itertools import combinations,product
from collections import Counter
C=((1,0,1),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(0,0,1))
P=list(combinations(range(4),2))
def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
def det(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def term(o):
    T=[P[i] for i in o]
    c=sign(sum(T,()))
    for i in range(4):
        cols=[u for p,u in zip(T,C) if i in p]
        if len(cols)!=3: return 0
        c*=det(cols)
    return c

count=Counter()
for o in product(range(6),repeat=6):
    a,b=term(o),term(o[1:]+o[:1])
    intended=sign(o) if len(set(o))==6 else 0
    count[(a-b,intended)]+=1
print(count)
assert count==Counter({(0,0):45936,(-1,1):360,(1,-1):360})
