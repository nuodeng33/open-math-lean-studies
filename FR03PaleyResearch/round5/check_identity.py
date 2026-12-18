# Brute-force checks of the round-5 fourth-moment identities (exact integer arithmetic).
import itertools, math, sys
def leg(p):
    t=[0]*p
    for x in range(1,p): t[x*x%p]=1
    return [0]+[1 if t[x] else -1 for x in range(1,p)]
def tr4(chi,p,L,a,d):
    B=[[chi[(a+i-d*j)%p] for j in range(L)] for i in range(L)]
    G=[[sum(B[i][j]*B[k][j] for j in range(L)) for k in range(L)] for i in range(L)]
    return sum(G[i][k]**2 for i in range(L) for k in range(L))
ok=True
for p in [13,17,29,37,41]:
    chi=leg(p)
    for L in range(2,min(7,(p-1)//2)+1):
        T=0; worst_a=0; worst_d=0
        per_d={}; per_a={}
        for a in range(p):
            for d in range(p):
                t=tr4(chi,p,L,a,d); T+=t
                per_d[d]=per_d.get(d,0)+t; per_a[a]=per_a.get(a,0)+t
        pred=L*L*(p*p-p)+L*L*(L-1)*(p-1)**2+L*L*(L-1)*(p*p-2*p)+L*L*(L-1)**2
        bd=2*L**3*p+3*L**4*math.sqrt(p)
        c1=(T==pred); c2=all(per_d[d]<=bd for d in range(1,p)); c3=all(per_a[a]<=bd for a in range(p))
        ok&=c1 and c2 and c3
        print(p,L,"joint",T,pred,c1,"per-d(sum over a)",c2,"per-a(sum over d)",c3)
print("ALL OK" if ok else "FAIL")
