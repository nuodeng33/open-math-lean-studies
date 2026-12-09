from pathlib import Path
exec(Path(__file__).with_name('verify-14-low-draft.py').read_text())
RR,qq,yy,tt=ring('q,Y,t',K)
z=RR.zero
def lift(c):return RR.ground_new(K(c))
def mul(*xs):
 out={0:RR.one}
 for a in xs:
  v={}
  for i,x0 in out.items():
   for j,y0 in a.items():v[i+j]=v.get(i+j,z)+x0*y0
  out={i:x0 for i,x0 in v.items() if x0}
 return out
def coeff(n,*products):
 return sum((u*v*c[n-i-j] for a,d,c in products for i,u in a.items() for j,v in d.items() if n-i-j in c and u and v and c[n-i-j]),z)
Dbase={12:RR.one,8:RR.one,4:lift(r),0:lift(b)}
def base(t0):
 Cbase={8:RR.one,4:2*qq-2,0:t0}
 Pbase={12:RR.one,8:1-2*qq}
 Pbase[4]=-coeff(24,(Dbase,Cbase,Pbase))
 Pbase[0]=-coeff(20,(Dbase,Cbase,Pbase))
 return Cbase,Pbase
def first(t0):
 Cbase,Pbase=base(t0)
 Hd={9:lift(h9),5:lift(h5),1:RR.one}
 Hc={5:-2*lift(h9)}
 Hp={9:lift(h9),5:lift(h5)+4*qq*lift(h9)}
 first=[(Hd,Cbase,Pbase),(Dbase,Hc,Pbase),(Dbase,Cbase,Hp)]
 Hc[1]=-coeff(25,*first)
 Hp[1]=-coeff(21,*first)
 return Cbase,Pbase,Hd,Hc,Hp,coeff(17,*first)
Cb,Pb,Hd,Hc,Hp,e=first(tt)
assert all(d2<=1 and d1==0 for d0,d1,d2 in e)
tk=RR.from_dict({(d0,d1,0):c for (d0,d1,d2),c in e.items() if d2==1})
print('t pivot degree in q',tk.degree(0),'num/den sizes',[(len(c.numer),len(c.denom)) for c in tk.values()],flush=True)
if tk.degree(0)>0:
 print('needs separate q-dependent pivot',flush=True)
 raise SystemExit
pivot=tk.get((0,0,0),K.zero)
assert pivot
t0=RR.from_dict({(d0,d1,0):-c/pivot for (d0,d1,d2),c in e.items() if d2==0})
print('pivot =', pivot, flush=True)
print('Y slopes =',[row[6] for row in m],flush=True)
Cbase,Pbase,Hd,Hc,Hp,check=first(t0)
assert not check
print('high first solved',flush=True)
def lev(k):return lift(m[k][5])+yy*lift(m[k][6])
Ad={10:lev(0),6:lev(1),2:lev(2)}
Ac={6:yy-2*Ad[10]}
Ap={10:Ad[10],6:Ad[6]-2*qq*Ac[6]}
second=[(Ad,Cbase,Pbase),(Dbase,Ac,Pbase),(Dbase,Cbase,Ap),(Hd,Hc,Pbase),(Hd,Cbase,Hp),(Dbase,Hc,Hp)]
Ac[2]=-coeff(26,*second)
Ap[2]=-coeff(22,*second)
print('t/low pivots ready; 22/26 recovered',flush=True)
e18=coeff(18,*second)
print('high second solved',flush=True)
Td={7:lev(3),3:lev(4)}
Tc={3:-2*Td[7]+(6*Ad[10]-2*yy)*lift(h9)}
Tp={7:Td[7],3:Td[3]-2*qq*Tc[3]}
third=[(Td,Cbase,Pbase),(Dbase,Tc,Pbase),(Dbase,Cbase,Tp),(Ad,Hc,Pbase),(Ad,Cbase,Hp),(Hd,Ac,Pbase),(Dbase,Ac,Hp),(Hd,Cbase,Ap),(Dbase,Hc,Ap),(Hd,Hc,Hp)]
for n,eq in [(18,e18),(23,coeff(23,*third)),(19,coeff(19,*third))]:
 print('row',n,'degree q',eq.degree(0),'degree Y',eq.degree(1),'coefficient sizes',[(k,len(c.numer),len(c.denom)) for k,c in eq.items()],flush=True)
 print('expr',eq.as_expr(),flush=True)
