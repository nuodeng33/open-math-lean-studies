"""Sparse 14-variable test with a diagonal and one cycle."""
import itertools as it
from fractions import Fraction as F
from rank import rank
def equations(v):
    # Q free away from cyclic adjacency. P uniquely solves off-diagonal equality.
    variables=[(i,j) for i,j in it.combinations(range(7),2) if j-i not in (1,6)]
    def q(i,j,e):return F(int(e==(i,j))-int(e==(j,i)))
    def p(i,j,e):
        if i==j:return F(0)
        return -(q(i,(j+1)%7,e)+q(j,(i+1)%7,e))/(j-i)
    def row(x,i):return [int(60*x(i,j,e)) for j in range(7) for e in variables]
    rows=[[int(60*sum(x(i,j,e)*v[i] for i in range(7))) for e in variables] for x in [p,q] for j in range(7)]
    short=[[int(60*x(i,j,e)) for e in variables] for x in [p,q] for j in range(7) for i in range(7)]
    return rows,short
def pick():
    for n in range(1,8):
        for supp in it.combinations(range(7),n):
            v=[int(i in supp) for i in range(7)]
            a,b=equations(v)
            r=rank(a)
            if r!=11:continue
            for k in range(14):
                ext=b[k*7:(k+1)*7]
                if rank(a+ext)!=14:continue
                ids=[]; mat=[]
                for j,row in enumerate(a+ext):
                    if rank(mat+[row])>len(mat):
                        ids.append(j)
                        mat.append(row)
                print('support',supp,'functional',k,'ids',ids)
                return mat
    return None
if __name__=='__main__':print(pick())
