"""Good-fiber diagnostics for the remaining J61 exact high equations."""
from flint import fmpz_mod_poly_ctx,fmpz_mod_mpoly_ctx,ctx
from pickle import load
from sys import argv
ctx.threads=1
rr,s,H=load(open('/tmp/mf25-resonance-active-low-singular-J61-high.pkl','rb'))
for p in map(int,argv[1:] or ['65537','65539','65543']):
 P=fmpz_mod_poly_ctx(p)
 def mp(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
 try: fs=P([mp(z) for z in rr]).factor()[1]
 except ValueError:continue
 print('p and r factor degrees',p,[(f.degree(),e) for f,e in fs],flush=True)
 for f,e in fs:
  if f.degree()!=1 or e!=1: continue
  root=-int(f[0])*pow(int(f[1]),-1,p)%p
  K=fmpz_mod_mpoly_ctx.get(('J','g','q','t'),p)
  def co(x,j,w):return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in x.to_dict().items() if v[j]==w})
  def sat(z,g):
   while z and (a:=z.gcd(g)).total_degree()>0:z=z//a
   return z
  def clear(z,j,pivot):
   c1,c0=co(pivot,j,1),co(pivot,j,0)
   assert c1 and z.degrees()[j]<=1
   return c1*co(z,j,0)-c0*co(z,j,1) if z.degrees()[j]>0 else z
  try: Y={n:K.from_dict({k:int(P([mp(u) for u in c])(root)) for k,c in D.items()}) for n,D in H.items()}
  except ValueError:continue
  T=co(Y[17],3,1);U=co(Y[23],1,1)
  print('residue',root,'pivots',T.degrees(),U.degrees(),flush=True)
  Z={i:sat(clear(y,3,Y[17]),T) for i,y in Y.items() if i!=17}
  M={i:sat(clear(y,1,Z[23]),T*U) for i,y in Z.items() if i!=23}
  print('raw exact-source reductions',[(n,y.degrees(),y.total_degree()) for n,y in M.items()],flush=True)
  G=M[19].gcd(M[18])
  print('first common plane',[(h.degrees(),e) for h,e in G.factor()[1]],flush=True)
  H0=G.gcd(M[15]);print('triple common plane',[(h.degrees(),e) for h,e in H0.factor()[1]],flush=True)
