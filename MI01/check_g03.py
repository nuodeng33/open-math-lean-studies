"""Exact rational examples on the d=c boundary in G03."""
from fractions import Fraction as Q

def adj(A):
    return [list(row) for row in zip(*A)]

def mul(A, B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def scale(c,A):
    return [[c*x for x in row] for row in A]

def gram(A):
    return mul(A,adj(A))

def frob2(A):
    return sum(x*x for row in A for x in row)

D = [[2,0],[0,1]]
I = [[1,0],[0,1]]
R = scale(Q(1,5),[[3,-4],[4,3]])
E = mul(mul(R,D),adj(R))
S = [[1,0],[0,-1]]
assert gram(R)==I and gram(D)!=gram(E)
def f4(B1,B2):
    a=[x+y for x,y in zip(D,scale(2,D))]
    b=[x+y for x,y in zip(B1,B2)]
    return frob2(gram(a+b))
assert mul(E,E)==gram(E)
assert (f4(scale(3,E),E),f4(scale(3,D),mul(D,S)),f4(scale(3,D),D))==(2687,2927,2975)
for name,J in [('pure alignment',scale(5,I)),('one saturated direction',[[5,0],[0,1]])]:
    assert max(gram(J)[0][0],gram(J)[1][1])==25
    print(f"{name}: d=c before reference normalization")
print("fourth powers: 2687 < 2975; 2927 < 2975; 2975 = 2975")
