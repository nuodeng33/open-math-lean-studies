def rem(A,B,mod):
 A=A[:]
 for i in range(len(A)-1,len(B)-2,-1):
  c=A.pop()%mod
  if not c:continue
  for j,s in enumerate(B[:-1]):
   k=i-(len(B)-1)+j
   A[k]=(A[k]-c*s)%mod
 return A
def mulx(C,H,mod):
 return rem([fmpq_poly()]+C,H,mod)
def det(M,mod):
 n=len(M);Cur={0:fmpq_poly([1])}
 for i in range(n):
  N={}
  for m,v in Cur.items():
   for j in range(n):
    if (m>>j)&1 or not M[j][i]:continue
    e=m|(1<<j);w=v*M[j][i]
    if (m>>j).bit_count()&1:w=-w
    N[e]=(N.get(e,fmpq_poly())+w)%mod
  Cur={k:v for k,v in N.items() if v}
  if not Cur:return fmpq_poly()
 return Cur.get((1<<n)-1,fmpq_poly())
