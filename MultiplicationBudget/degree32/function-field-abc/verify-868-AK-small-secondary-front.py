from sympy import *
import sys,re
from pathlib import Path
data=Path(sys.argv[1]).read_text()
A,R,P,K,D,L,U,B,t,e,a,l,tt,rr=symbols('A RR PP KK11 DD LL U B t eps a l tt rr')
f={k:sympify(re.search(r'(?m)^MF856_T_R_LATE_WEIGHTED '+k+r' 3 (.+)$',data)[1],locals={str(x):x for x in (A,R,P,K,D,L,U,B,t)}) for k in ['15','17','18','L5','L6']}
sub={'A':{A:1,P:e,K:(U-2*D)*e,L:l*e**2,t:tt*e**2,R:rr*e**2},'K':{K:1,A:(-2*P-L/3)*e,P:P*e,L:L*e,t:tt*e**2,R:rr*e**2}}
for K0,s in sub.items():
 rows=[factor(expand(p.subs(s,simultaneous=True)).coeff(e,2)) for p in f.values()]
 for k,r in zip(f,rows):print('ROW',K0,k,r)
 ss=solve(rows[2:3]+rows[4:5] if K0=='A' else rows[1:2]+rows[3:4],(tt,rr))
 rest=[factor(z.subs(ss)) for z in rows]
 print('SOL',K0,ss,'REST',rest)
 if K0=='A':
  print('RESULTANT',factor(resultant(rest[0],rest[1],l)))
 else:
  for name,z in [('P1',{P:1}),('P0',{P:0,L:1})]:
   print('K CASE',name,[factor(w.subs(z)) for w in rest])
def rd(k,i):return sympify(re.search(r'(?m)^MF856_T_R_LATE_WEIGHTED '+k+' '+str(i)+r' (.+)$',data)[1],locals={str(x):x for x in (A,R,P,K,D,L,U,B,t)})
for axis,s in sub.items():
  z=rd('L3',3)+(B*A*rd('19',2) if axis=='A' else 0)
  z=factor(expand(z.subs(s,simultaneous=True)).coeff(e,2))
  print('CORRECTED L3',axis,z)
  if axis=='A': print('CORRECTED L3 remaining', factor(z.subs({D:2*U/5,l:-1,tt:0,rr:-S(3)/2})))
def front(axis,k):
    return expand(rd(k,3).subs(sub[axis],simultaneous=True)).coeff(e,2)
sa=solve([front('A','18'),front('A','L6')],(tt,rr))
assert sa=={tt:5*l+5,rr:l/2-1}
assert expand(resultant(front('A','15').subs(sa),front('A','17'),l)-45*(5*D-2*U)*(8*D-3*U))==0
assert simplify(front('A','15').subs(sa).subs(D,2*U/5)-3*U*(l+1))==0
sk=solve([front('K','17'),front('K','L5')],(tt,rr))
assert expand(front('K','15').subs(sk)+4*(3*L**2+50*L*P-30*P**2))==0
assert discriminant(3*L**2+50*L-30,L)==2860
print('PASS exact secondary fronts and obstruction')
