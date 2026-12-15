"""Exact integer check of G01's non-proportional row example at p=4."""

def trans(a):
    return tuple(zip(*a))

def mult(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in trans(b)) for row in a)

def frob2(a):
    return sum(x*x for row in a for x in row)

D = ((2,0),(0,1))
U = ((0,-1),(1,0))
J = ((3,2),(-2,3))  # 3 I + 2 U*
assert mult(J,trans(J)) == ((13,0),(0,13))
T = ((2,0,4,0),(0,1,0,2),(6,0,0,-2),(0,3,1,0))
R = mult(T,trans(T))
cross = tuple(row[2:] for row in R[:2])
assert cross == mult(mult(D,J),D)
u,v,c = 5,10,5
g = frob2(mult(D,D))
a,b,k = frob2(R),g*(u*u+v*v+2*13),g*(u*u+v*v+2*c*c)
assert (a,b,k) == (2495,2567,2975) and a < b < k
print("exact G01 fourth-power comparison:", a, b, k)
