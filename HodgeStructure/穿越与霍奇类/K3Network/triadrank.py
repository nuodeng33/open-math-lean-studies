from triad import *
def power(M,k):
    return wedge(*(M for _ in range(k)))
def exp(M):
    return [ {u:a//factorial(i) for u,a in power(M,i).items()} for i in range(5)]
def total(M):
    ans={}
    for t in exp(M):
        ans=add(ans,t)
    return ans
def A(i):
    return add(unit,scale(-4,top[i]))
d,e=[a[3] for a in axes3[:2]]
for m,u,v in [(1,1,8),(1,1,7),(1,1,9),(-1,1,8),(1,-1,8),(1,0,7),(2,1,8)]:
    K=total(add(scale(m,Q),scale(u,e)))
    M=total(add(add(scale(m,Q),scale(u,e)),scale(v,d)))
    print((m,u,v),
      -9*vol(K,A(1),A(2),top[0]),
      -9*vol(K,A(1),A(2)),
      27*vol(M,A(0),A(1),A(2)),
      (-6)**3*vol(M,axes3[0][0],axes3[1][1],axes3[2][2]))
print("mixed",vol(d,e,Q,Q)//2,vol(d,e,top[2]))