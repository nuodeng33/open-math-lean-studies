from pickle import load
p=65537
A,B,_=load(open('/tmp/mf25-p1-proj-results.pkl','rb'))
deg=lambda s,k:max(a[k] for a in s)
print(deg(A,0),deg(A,1),deg(B,0),deg(B,1))
for Z in [A,B]:
 for i in range(deg(Z,0)+1):
  vals=[]
  for j in range(deg(Z,1)+1):
   v=Z.get((i,j),0)
   vals.append(int(v.numerator)*pow(int(v.denominator),-1,p)%p)
  print(*vals)
