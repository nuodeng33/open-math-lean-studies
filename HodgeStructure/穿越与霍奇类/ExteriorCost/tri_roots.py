from math import factorial as f
from itertools import product
M=(3,2,1,1,1)
W=((2,0,0,0,1),(0,3,0,1,1),(1,1,0,0,2),(0,0,0,5,0),(0,0,7,0,0))
a=(1,3,5,28,33)
assert all(sum(i*j for i,j in zip(v,a))%35==0 for v in W)
B=[]
for x in product(*(range(3*s+1) for s in M)):
    if sum(x)<2:continue
    w=[sum(i*j for i,j in zip(v,x)) for v in zip(*W)]
    if min(w)>=sum(x)-1:B.append((x,w))
assert B==[(M,[7]*5)]
def group(t):
    k=1
    for u in M:k*=f(t*u)
    return k
n=f(7)//group(1)
h=f(14)//group(2)-n*n//2
r=f(21)//group(3)-n*h-n**3//6
print(B,n,h,r,r%3)
A0=group(3)//group(1)**3//6
A1=group(3)//group(1)//group(2)
print(f(21),group(3),A0,A1, f(14),group(2))
