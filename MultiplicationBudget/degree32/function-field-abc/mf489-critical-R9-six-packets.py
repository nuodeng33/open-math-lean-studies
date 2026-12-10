from pathlib import Path
import sys
ns={'__name__':'loaded'}
s=Path(__file__).with_name('mf478-original-full-fiber-exclusion.py').read_text()
exec(s.split('nclosed=0')[0],ns)
globals().update(ns)
seen=[]
def solve(F0,M):
 M=list(map(list,M));piv=[];k=0
 for j in range(len(M[0])-1):
  i=next((i for i in range(k,len(M)) if M[i][j]),None)
  if i is None:continue
  M[k],M[i]=M[i],M[k]
  c=F0.inv(M[k][j]);M[k]=[F0.mul(c,u) for u in M[k]]
  for i in range(len(M)):
   if i==k:continue
   c=M[i][j];M[i]=[sub(v,F0.mul(c,w)) for v,w in zip(M[i],M[k])]
  piv.append(j);k+=1
 assert piv==list(range(len(M[0])-1)),piv
 assert all(not any(row) for row in M[k:]),M[k:]
 return [r[-1] for r in M[:k]]
def deriv(terms,j):
 out=[]
 for v,c in terms:
  if v[j]%23:
   w=v[:];w[j]-=1
   out.append((w,c*v[j]%23))
 return out
for d,cs,e,n,c in packet:
 if d==1:continue
 F0=F(cs);r=F0.mod(b'\0\1')
 for b in split_b(F0,d,n,[bytes(a) for a in c]):
  tag=(d,cs if d<=9 else cs[:5])
  V=[b,r,b'',b'',b'',b'']
  a,l,i=[via(F0,z,V) for z in data['guards']]
  if not a:continue
  ai=F0.inv(a);V[4]=F0.mul(l,ai);V[5]=F0.mul(i,ai)
  Td=F0.mul(C(3),add(F0,C(2),V[4]))
  if not Td:continue
  qg=[]; q_pivot=False
  for row,m in zip(raw,[2,4,4,4,4,6]):
   mx=max(k for b0,r0,k,c0 in row)
   L=[[] for _ in range(mx+1)]
   for b0,r0,k,c0 in row:L[k].append(([b0,r0],int(c0)%23))
   U=trim([via(F0,Z,V[:2]) for Z in L])
   q_pivot|=len(U)-1==m
   qg=GCD(qg,U,F0)
  assert q_pivot and len(qg)==2,(tag,len(qg))
  V[2]=root(F0,qg);E=via(F0,data['E18'],V);V[3]=F0.mul(F0.mul(E,C(-1)),F0.inv(Td))
  A=original(F0,V);assert rankdet(F0,A)[0]==5
  sol=solve(F0,[row[:5]+[F0.mul(row[5],C(-1))] for row in A])
  JL=[]
  for j in [0,1]:
   ap,lp,ip=[via(F0,deriv(z,j),V) for z in data['guards']]
   JL.append([F0.mul(ai,sub(lp,F0.mul(V[4],ap))),F0.mul(ai,sub(ip,F0.mul(V[5],ap)))])
  def derivative(X,j):
   U=via(F0,deriv(X,j),V)
   if j<2:
    for v in [0,1]:U=add(F0,U,F0.mul(JL[j][v],via(F0,deriv(X,v+4),V)))
   return U
  J=[ [derivative(data['E18'],j) for j in range(4)]+[b'']*5 ]
  for idx,P in enumerate(data['rows']):
   flat=[]
   for j in range(4):
    z=derivative(P[5],j)
    for k,s in enumerate(sol):z=add(F0,z,F0.mul(derivative(P[k],j),s))
    flat.append(z)
   J.append(flat+A[idx][:5])
  rk,dt=rankdet(F0,J)
  # Check with the independent unreduced 11-column Jacobian in which
  # l and i remain variables and actual guards become two equations.
  def partial(P,j):
   M=via(F0,deriv(P[5],j),V)
   for k,h in enumerate(sol):M=add(F0,M,F0.mul(via(F0,deriv(P[k],j),V),h))
   return M
  K=[[via(F0,deriv(data['E18'],j),V) for j in range(4)]+[b'']*5+
       [via(F0,deriv(data['E18'],j),V) for j in [4,5]]]
  for j,P in enumerate(data['rows']):
   K.append([partial(P,v) for v in range(4)]+A[j][:5]+[partial(P,v) for v in [4,5]])
  for v in [0,1]:
   fun=[sub(F0.mul(V[v+4],via(F0,deriv(data['guards'][0],j),V)),
           via(F0,deriv(data['guards'][v+1],j),V)) for j in range(2)]
   K.append(fun+[b'']*7+([a,b''] if v==0 else [b'',a]))
  rr,dd=rankdet(F0,K)
  assert rk==9 and rr==11 and dd==F0.mul(F0.mul(a,a),dt)
  assert sol[-1] and rankdet(F0,[row[:5] for row in A[:4]])[0]==4
  terms=json.loads(Path(sys.argv[5]).read_text())['R9z13']
  Q9=via(F0,terms,[b,r,V[4],V[5],*sol[:3]])
  print('489 R9z13 at degree',d,'nonzero',bool(Q9),'prefix',list(Q9)[:12],flush=True)
  assert Q9
  seen.append(d)
  print('480 regular full necessary-system Jacobian',tag,'rank',rk,'detprefix',list(dt)[:12],'delta_nonzero',bool(sol[-1]),'low_rank',rankdet(F0,[row[:5] for row in A[:4]])[0],flush=True)

assert seen==[3,5,7,79,123,293] and sum(seen)==510
print('483 MF25_CRITICAL_A1_SIX_SIMPLE_HENSEL_PACKETS',seen,sum(seen),flush=True)

print('489 MF25_ALL_SIX_ORIGINAL_Y10_EVEN_POLE_LEADS',flush=True)
