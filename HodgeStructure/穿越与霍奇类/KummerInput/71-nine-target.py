"""Exact covariance and normalization, right down to the precolumns."""
from pathlib import Path
exec((Path(__file__).resolve().parent/'66-aperture.py').read_text(encoding='utf8'),globals())
I4=[[int(i==j)for i in range(4)]for j in range(4)]
S0=[[(-1)**i*int(i==j)for i in range(4)]for j in range(4)]
S1x=[[int((i^1)==j)for i in range(4)]for j in range(4)]
S2x=[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]]
Ex=[ext(row)for row in rows]
Eps=[1,1,1,-1,-1,-1]
def qmat(A,k):
  result={}
  for i,r in enumerate(A):
    for j,c in enumerate(r):
        if c==0 or i>j:continue
        if i==j:result=ax(result,c,Ex[i][k])
        else:
            qq=ext([sumof(a,b)for a,b in zip(rows[i],rows[j])])[k]
            result=ax(result,c,sumof(qq,scale(-1,Ex[i][k]),scale(-1,Ex[j][k])))
  return result
def dy(A,Z):
 out=defaultdict(int)
 for m,b in Z.items():
  for j in range(16):
   bit=1<<j
   if not m&bit:continue
   h=m-bit
   for i in range(4):
      k=4*i+j%4
      if h>>k&1 or not A[i][j//4]:continue
      s=((h&(bit-1)).bit_count()+(h&((1<<k)-1)).bit_count())%2
      out[h+(1<<k)]+=(-1)**s*b*A[i][j//4]
 return clean(out)
def kj(A,k,W):
 p=qmat(A,k+1)
 return ax(mul(p,W),Eps[k],lower(p,W))
def actCols(W,SG):
 T=[scale(F(1,2),ax(mul(qmat(I4,k+1),W),-Eps[k],lower(qmat(I4,k+1),W)))for k in range(6)]
 Y=[scale(F(-1,2),dy(A,W))for A in SG]
 for a,A in enumerate(SG):
  for i in range(6):
    assert not kj(A,i,W)
    for k,U in enumerate(T):
        assert kj(A,i,U)==scale(2*Eps[i]*(i==k),Y[a])
    for b,U in enumerate(Y):
        assert kj(A,i,U)==scale(2*(a==b),T[i])
 return T+Y
Tbase=actCols(rowsBase(),[S0,S1x])
for i in range(8):
 original=sumof(mul(X[i],D),mul(Y[i],C))
 # use only one order, no reindex here
 assert Tbase[i]==scale(3,normalized(original))
print("PASS all pre-column equations")
