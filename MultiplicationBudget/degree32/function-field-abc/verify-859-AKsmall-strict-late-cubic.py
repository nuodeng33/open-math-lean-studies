from pathlib import Path
from sympy import symbols,sympify,expand,groebner,factor,sqf_list
A,K,D,L,P,t,R,U,B=symbols('A KK11 DD LL PP t RR U B')
vars=(A,K,D,L,P,t,R)
ctx={str(x):x for x in (*vars,U,B)}
txt=(Path(__import__('sys').argv[1])/'mf856-AKsmall-late-tR-four-row'/'run.log').read_text()
eq={}
for line in txt.splitlines():
 if 'MF856_T_R_LATE_WEIGHTED' not in line:continue
 _,n,k,v=line.split(' ',3)
 if (n=='19' and k=='2') or (n in ('15','17','18','L3','L5','L6') and k=='3'):
  eq[n]=expand(sympify(v,locals=ctx).subs({B:1,U:1}))
for label,spec in [('P1',{P:1}),('P0L1',{P:0,L:1}),('PL0A1',{P:0,L:0,A:1}),('PLA0K1',{P:0,L:0,A:0,K:1})]:
 r=[expand(x.subs({**spec,t:0,R:0})) for x in eq.values()]
 var=[v for v in vars if v not in spec and v not in (t,R)]
 print('MF859_START',label,var,flush=True)
 gs=groebner(r,*var,order='grevlex')
 print('MF859_BASIS',label,gs.is_zero_dimensional,len(gs.polys),[factor(g.as_expr()) for g in gs.polys],flush=True)
 if gs.is_zero_dimensional:
  lx=gs.fglm('lex')
  print('MF859_LEX',label,[factor(g.as_expr()) for g in lx.polys],flush=True)
