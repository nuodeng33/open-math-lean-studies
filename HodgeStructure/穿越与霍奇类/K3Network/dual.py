"""Independent characteristic-zero checks. No imports from the tangent or coefficient scripts."""
from fractions import Fraction
from itertools import combinations
from functools import lru_cache

def det(m):
    M=[list(row) for row in m]
    R=1
    for i in range(len(M)):
        sw=next((k for k in range(i,len(M)) if M[k][i]),None)
        if sw is None:return 0
        if sw!=i: M[sw],M[i]=M[i],M[sw]; R=-R
        v=M[i][i]
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                n=M[j][k]*v-M[j][i]*M[i][k]
                den=1 if i==0 else M[i-1][i-1]
                assert n%den==0
                M[j][k]=n//den
    return M[-1][-1]*R

def matrix():
    N=7
    def d(l,s,i,j):
        if l[0]!=s:return 0
        return int(l[1:]==(i,j))-int(l[1:]==(j,i))
    basis=[(s,i,j)for s in range(2) for i,j in combinations(range(N),2)]
    sym=[[(j-i)*d(l,0,i,j)+d(l,1,i,(j+1)%7)+d(l,1,j,(i+1)%7) for l in basis] for i in range(N) for j in range(i,N)]
    h=[[d(l,k,0,j)+d(l,k,3,j) for l in basis] for k in range(2) for j in range(7)]
    extra=[[d(l,0,i,5) for l in basis] for i in [1,2,4]]
    return sym+[h[k] for k in [0,1,2,4,5,6,7,8,9,12,13]]+extra

@lru_cache(None)
def parts(n,k,b):
    if k==0:return ((),)if n==0 else ()
    return tuple((h,)+a for h in range(min(n,b),-1,-1)
        if n-h<=h*(k-1) for a in parts(n-h,k-1,h))
@lru_cache(None)
def lr(a,b,c):
    # Read skew tableaux from upper right, one row at a time.
    k=len(a)
    if any(max(a[j],b[j])>c[j] for j in range(k)) or sum(a)+sum(b)!=sum(c):return 0
    used=[0]*k
    def dfs(i,prev):
        if i==k:return 1
        current=[-1]*c[i]
        def fill(j):
            if j<a[i]:return dfs(i+1,current)
            lo=prev[j]+1 if i else 0
            hi=current[j+1] if j+1<c[i] else i
            v=0
            for r in range(lo,hi+1):
                if used[r]>=b[r] or (r and used[r]>=used[r-1]):continue
                current[j]=r
                used[r]+=1
                v+=fill(j-1)
                used[r]-=1
            return v
        return fill(c[i]-1)
    return dfs(0,None)
def coef(k,b):
    a=tuple(range(k-1,-1,-1))
    target=tuple(2*k-3-y for y in reversed(b))
    return sum(lr(a,a,w)*lr(w,a,target) for w in parts(k*(k-1),k,2*k-3))

if __name__=='__main__':
    D=det(matrix())
    assert D
    print('42 rows, determinant',D)
    small=coef(3,(0,0,0))
    full=coef(7,(11,1,1,1,0,0,0))
    omitted=coef(7,(12,1,1,0,0,0,0))
    print('Schur coefficients',small,full,omitted)
    assert (small,full,omitted)==(2,852,0)
    print('degrees',2**9*small, 2**20*full)
    print('ratio',Fraction(2**50,2**20*full))
