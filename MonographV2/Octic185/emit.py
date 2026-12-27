#!/usr/bin/env python3
"""Emit exact original Q185 compact coefficient identities in outer-variable
slices. Plan derives one common inner radix/order from all five compact JSON
certificates. Every selected identity uses actual original rows and verified
base GB polynomials, with exact packed integer bounds.
--part plan computes the common plan; other parts emit one source or manifest.
"""
import argparse,json,lzma,re,hashlib,itertools,sys,math
from pathlib import Path
p=10007;base=list('gxtucr');dirs=list('afsnm');full=list('afgxtucsrnm')
ap=argparse.ArgumentParser();ap.add_argument('--part',choices=['plan','shared','weights','base','pairs','check','check-group','consumer','target','final','manifest'],required=True)
ap.add_argument('--cofactors',nargs='*');ap.add_argument('--cofactor');ap.add_argument('--packed-data',action='store_true');ap.add_argument('--plan-file');ap.add_argument('--plan-json');ap.add_argument('--component',type=int,choices=range(5));ap.add_argument('--degree',type=int);ap.add_argument('--degrees');ap.add_argument('--grouping');
def emit_source(argv,A):
 args=ap.parse_args(argv)
 assert A[185][:2]==['reflection_octic_rank','qsq0']
 p=10007
 def parse(text,vs):
  out={}
  for term in re.findall(r'[+-]?[^+-]+',text.strip().replace(' ','')):
   c=-1 if term.startswith('-') else 1;e=[0]*len(vs)
   for z in term.lstrip('+-').split('*'):
    if z.isdigit():c*=int(z);continue
    v,_,b=z.partition('^');e[vs.index(v)]+=int(b) if b else 1
   e=tuple(e);out[e]=(out.get(e,0)+c)%p
  return {e:c for e,c in out.items() if c}
 RR=[parse(q,full)for q in A[185][2].split('\n',2)[2].split(',') if q.strip()];assert len(RR)==26
 def col(q,k):
  out={}
  for e,c in q.items():
   de=tuple(e[full.index(v)]for v in dirs);ex=tuple(e[full.index(v)]for v in base)
   assert sum(de)==1
   if de[k]:out[ex]=c
  return out
 V=[[col(q,k)for k in range(5)]for q in RR[3:11]]
 GB=[parse(q,base)for q in A[185][3].split('[',1)[1].split(']')[0].split(',')[5:]]
 assert len(GB)==10 and GB==[parse(q,base)for q in A[177][3].split('[',1)[1].split(']')[0].split(',')[5:]]
 Z=(0,)*6;one={Z:1};negative={Z:p-1}
 def de(q):return {tuple(e):int(c)for e,c in q if c}
 def coRead(path):
  r=json.load(sys.stdin if path=='-' else open(path));assert r['schema']=='octic-q185-compact-cofactor-v1' and r['chart']==185
  assert len(r['directionCofactor'])==8 and len(r['baseCofactor'])==5 and all(len(q)==10 for q in r['baseCofactor'])
  return r['target'],[de(q)for q in r['directionCofactor']],[[de(q)for q in l]for l in r['baseCofactor']]
 def fullpairs(t,W,C,k):
  return [(f'W{j}',W[j],f'V{j}_{k}',V[j][k])for j in range(8)]+[(f'B{k}_{i}',C[k][i],f'G{i}',GB[i])for i in range(10)]+([('Neg',negative,'One',one)]if k==t else [])
 def split(q,outer,inner):
  s={}
  for e,c in q.items():
   s.setdefault(e[outer],{})[tuple(e[i]for i in inner)]=c
  return s
 def degrees(q):return [max((e[i]for e in q),default=0)for i in range(len(next(iter(q),())))]
 def bounds(q,n=5):return [max((e[i]for e in q),default=0)for i in range(n)]
 def mass(q):return sum(q.values())
 def atdegree(L,e):
  return [(a,aa,b,bb)for A,SA,B,SB in L for a,aa in SA.items()for b,bb in SB.items()if a+b==e]
 def splitpairs(L,outer,inner):return [(a,split(q,outer,inner),b,split(r,outer,inner))for a,q,b,r in L]
 def maxouter(L):return max((a+b for _,A,_,B in L for a in A for b in B),default=0)
 def params(L,e,D):
  total=last=0;n=0
  for a,q,b,r in atdegree(L,e):
   ds=[i+j for i,j in zip(bounds(q),bounds(r))];assert all(j<D for j in ds),('radix',e,ds,D)
   last=max(last,sum(j*D**i for i,j in enumerate(ds)));total+=mass(q)*mass(r);n+=1
  k=last.bit_length();M=total//p;bits=64
  while max(total+1,p*(2**k*M)+1)>=2**bits:bits+=32
  return dict(bits=bits,k=k,M=M,maxkey=last,mass=total,products=n,bytes=(last+1)*bits//8)
 if args.part=='plan':
  assert args.cofactors and len(args.cofactors) in (1,5)
  allr=[coRead(q)for q in args.cofactors];assert len(allr)==1 or sorted(r[0]for r in allr)==list(range(5))
  pairss=[fullpairs(t,W,C,k)for t,W,C in allr for k in range(5)]
  glob=[0]*6
  for L in pairss:
   for _,q,_,r in L:
    a=bounds(q,6);b=bounds(r,6)
    glob=[max(h,i+j)for h,i,j in zip(glob,a,b)]
  plans=[]
  for outer in range(6):
   # place highest-exponent inner variables at least significant digit;
   # tie deterministic original variable order.
   inner=sorted((i for i in range(6)if i!=outer),key=lambda i:(-glob[i],i))
   D=max(glob[i]for i in inner)+1
   pix=[splitpairs(q,outer,inner)for q in pairss]
   allparams=[params(q,e,D)for q in pix for e in range(maxouter(q)+1)]
   plans.append(dict(outer=outer,inner=inner,radix=D,peakBytes=max(r['bytes']for r in allparams),totalBytes=sum(r['bytes']for r in allparams),identities=len(allparams),products=sum(r['products']for r in allparams),maxProductCount=max(r['products']for r in allparams)))
  plan=dict(min(plans,key=lambda r:(r['peakBytes'],r['totalBytes'],r['identities'])))
  plan['schema']='octic-q185-outer-plan-v1';plan['bounds']=glob;plan['alternatives']=plans;plan['provisional']=len(allr)!=5
  print(json.dumps(plan,sort_keys=True,indent=2));return
 assert args.plan_file or args.plan_json
 plan=json.loads(args.plan_json) if args.plan_json else json.load(open(args.plan_file));outer=plan['outer'];inner=plan['inner'];D=plan['radix'];assert sorted([outer]+inner)==list(range(6))
 prefix='OcticDirect'
 def tree(q):
  keys=sorted((sum(e[i]*D**i for i in range(5)),c)for e,c in q.items());assert all(all(0<=i<D for i in e)for e in q)
  def f(L):
   if not L:return '.leaf 0 []'
   if len(L)<=48:
    o=L[0][0]
    if args.packed_data and args.part in ('weights','base'):
     raw=sum((((j-o)<<14)|c)<<(80*i)for i,(j,c)in enumerate(L))
     dec=[];n=raw
     while n:
      v=n%(1<<80);dec.append((v>>14,v%16384));n>>=80
     assert dec==[(j-o,c)for j,c in L] and len(dec)==len(L)
     return '.leaf '+str(o)+' (unpackSPoly '+str(len(L))+' '+hex(raw)+')'
    return '.leaf '+str(o)+' ['+','.join(f'({j-o},{c})'for j,c in L)+']'
   n=len(L)//2;return '.node ('+f(L[:n])+') ('+f(L[n:])+')'
  return f(keys)
 def lit(xs):return '['+','.join(map(str,xs))+']'
 def pairs(xs):return '['+','.join(f'({a},{b})'for a,b in xs)+']'
 def sliceDef(n,q):
  S=split(q,outer,inner)
  return 'def '+n+' : List OuterSlice := ['+','.join(f'⟨{e},{tree(s)},{lit(bounds(s))}⟩'for e,s in sorted(S.items()))+']'
 def header(imps):
  return [f'import BReflection.{m}'for m in imps]+['namespace MultiplicationBudget.BReflection.OcticRank','open MultiplicationBudget.BReflection.Kronecker','open MultiplicationBudget.BReflection.TransferWide','open scoped BigOperators','noncomputable section','set_option maxRecDepth 60000','set_option maxHeartbeats 12000000']
 footer=['end','end MultiplicationBudget.BReflection.OcticRank']
 def emit(L):print('\n'.join(L+footer))
 def mkraw(q):
  z=sorted((sum(k*32**i for i,k in enumerate(e)),c)for e,c in q.items());return z,hex(sum(((j<<14)|c)<<(80*i)for i,(j,c)in enumerate(z)))
 raws=[mkraw(q)[1]for q in RR]
 if args.part=='shared':
  L=header(['OcticOuterSlices','OcticRankColumns','OcticDirectionIdeal'])
  L.append(f'def qDirectInner {{K:Type*}} (x:ℕ→K):Fin 5→K := !['+','.join('x '+str(full.index(base[i]))for i in inner)+']')
  L.append(f'def qDirectOuter {{K:Type*}} (x:ℕ→K):K := x {full.index(base[outer])}')
  L.append('def qDirectOrig : List ℕ := ['+','.join(raws)+']')
  for j,row in enumerate(V):
   for k,q in enumerate(row):L.append(sliceDef(f'qDV{j}_{k}',q))
  for i,q in enumerate(GB):L.append(sliceDef(f'qDG{i}',q))
  L+= [sliceDef('qDNeg',negative),sliceDef('qDOne',one)]
  L.append('def qDVData : Fin 8→Fin 5→List OuterSlice := !['+','.join('!['+','.join(f'qDV{j}_{k}'for k in range(5))+']'for j in range(8))+']')
  L.append('def qDGData : Fin 10→List OuterSlice := !['+','.join(f'qDG{i}'for i in range(10))+']')
  L.append(f'def qDVVal {{K:Type*}} [CommSemiring K] (x:ℕ→K) (j:Fin 8) (k:Fin 5):K := outerValue 5 {D} (qDirectInner x) (qDirectOuter x) (qDVData j k)')
  L.append(f'def qDGVal {{K:Type*}} [CommSemiring K] (x:ℕ→K) (i:Fin 10):K := outerValue 5 {D} (qDirectInner x) (qDirectOuter x) (qDGData i)')
  # exact actual row semantics
  for j in range(8):
   k=3+j;q=mkraw(RR[k])[0]
   L.append(f'''theorem qDV{j}_eval {{K:Type*}} [CommRing K] (x:ℕ→K):
     (∑ k:Fin 5,qDVVal x {j} k*octDirection x k.val)=evalSPoly 11 x {pairs(q)}:=by
   norm_num [qDVVal,qDVData,{','.join(f'qDV{j}_{k}'for k in range(5))},
     outerValue,evalRadixTree,evalRadixFlat,shiftList,qDirectInner,qDirectOuter,
     octDirection,evalSPoly,evalMKey,Fin.sum_univ_succ,Fin.prod_univ_succ]
   ring''')
  for i in range(10):
   L.append(f'''theorem qDG{i}_eval {{K:Type*}} [CommRing K] (x:ℕ→K):
     qDGVal x {i}=baseGB{i+1} (x 2) (x 3) (x 4) (x 5) (x 6) (x 8):=by
   norm_num [qDGVal,qDGData,qDG{i},outerValue,evalRadixTree,evalRadixFlat,shiftList,
     qDirectInner,qDirectOuter,baseGB{i+1},Fin.prod_univ_succ]
   ring''')
  for i in range(3):
   q=mkraw(RR[i])[0]
   L.append(f'''theorem qDB{i}_zero {{K:Type*}} [CommRing K] (x:ℕ→K)
     (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
     baseRow{i+1} (x 2) (x 3) (x 4) (x 5) (x 6) (x 8)=0:=by
   have hq:=h (qDirectOrig[{i}]!) (by decide +kernel)
   rw [show unpackSPoly 512 (qDirectOrig[{i}]!)={pairs(q)} by decide +kernel] at hq
   unfold baseRow{i+1}
   norm_num [evalSPoly,evalMKey] at hq
   linear_combination hq''')
  L.append('''theorem qDV_zero {K:Type*} [CommRing K] (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    ∀ j:Fin 8,∑ k:Fin 5,qDVVal x j k*octDirection x k.val=0:=by
  intro j
  fin_cases j''')
  for j in range(8):
   k=3+j;q=mkraw(RR[k])[0]
   L.append(f'''  · have hq:=h (qDirectOrig[{k}]!) (by decide +kernel)
     rw [show unpackSPoly 512 (qDirectOrig[{k}]!)={pairs(q)} by decide +kernel] at hq
     change (∑ k:Fin 5,qDVVal x {j} k*octDirection x k.val)=0
     exact (qDV{j}_eval x).trans hq''')
  L.append('''theorem qDG_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    ∀ i:Fin 10,qDGVal x i=0:=by
  have hb:=octic_common_base_all_zero hp (x 2) (x 3) (x 4) (x 5) (x 6) (x 8)
    (qDB0_zero x h) (qDB1_zero x h) (qDB2_zero x h)
  intro i
  fin_cases i''')
  for i in range(10):L.append(f'  · change qDGVal x {i}=0\n    exact (qDG{i}_eval x).trans (hb {i})')
  L.append(f'''theorem qDNeg_eval {{K:Type*}} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
     outerValue 5 {D} (qDirectInner x) (qDirectOuter x) qDNeg = -1:=by
   norm_num [qDNeg,outerValue,evalRadixTree,evalRadixFlat,shiftList,Fin.prod_univ_succ]
   linear_combination hp
 theorem qDOne_eval {{K:Type*}} [CommRing K] (x:ℕ→K):
     outerValue 5 {D} (qDirectInner x) (qDirectOuter x) qDOne = 1:=by
   norm_num [qDOne,outerValue,evalRadixTree,evalRadixFlat,shiftList,Fin.prod_univ_succ]
 #print axioms qDV_zero
 #print axioms qDG_zero''')
  emit(L);return
 if args.part=='final':
  L=header([f'{prefix}T{t}Final'for t in range(5)])
  L.append('''theorem q185_compact_all_directions_zero {K:Type} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    ∀ i:Fin 5,octDirection x i.val=0:=by
  intro i
  fin_cases i''')
  for t in range(5):L.append(f'  · exact qDT{t}_zero hp x h')
  L.append('''theorem q185_compact_direction_ideal:
    ∀ i:Fin 5,(MvPolynomial.X (octDirectionIndex i):MvPolynomial (Fin 11) (ZMod 10007))∈
      Ideal.span {g|∃ raw∈qDirectOrig,g=spolyToMvPoly 10007 11 (unpackSPoly 512 raw)} :=
  octic_direction_mem_of_zero qDirectOrig 512 q185_compact_all_directions_zero
#print axioms q185_compact_direction_ideal''')
  emit(L);return
 t,W,C=coRead(args.cofactor);tpre=f'{prefix}T{t}';npre=f'qDT{t}';k=args.component
 def wt(j):return f'{npre}W{j}'
 def bt(k,i):return f'{npre}B{k}_{i}'
 def pairname(k):return f'{npre}Pairs{k}'
 def cmod(k):return f'{tpre}C{k}'
 def evalargs():return f'5 {D} (qDirectInner x) (qDirectOuter x)'
 if args.part=='weights':
  L=header(['OcticDirectShared'])
  for j,q in enumerate(W):L.append(sliceDef(wt(j),q))
  L.append(f'def {npre}WData:Fin 8→List OuterSlice:=!['+','.join(wt(j)for j in range(8))+']')
  L.append(f'def {npre}WVal {{K:Type*}} [CommSemiring K] (x:ℕ→K) (j:Fin 8):K:=outerValue {evalargs()} ({npre}WData j)')
  emit(L);return
 if args.part=='target':
  L=header([f'{cmod(j)}Consume'for j in range(5)])
  L.append(f'def {npre}BVal {{K:Type*}} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=!['+','.join(f'{npre}B{j}Val x'for j in range(5))+']')
  L.append(f'''theorem {npre}_zero {{K:Type*}} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
     (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
     octDirection x {t}=0:=by
   apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
     ({npre}WVal x) ({npre}BVal x) {t} (qDV_zero x h) (qDG_zero hp x h)
   intro i
   fin_cases i''')
  for j in range(5):L.append(f'  · exact {npre}C{j}_relation hp x')
  L.append(f'#print axioms {npre}_zero');emit(L);return
 def stats(k):
  L=splitpairs(fullpairs(t,W,C,k),outer,inner);d=maxouter(L)
  return d,[params(L,e,D)for e in range(d+1)]
 if args.part=='manifest':
  print(json.dumps(dict(target=t,radix=D,components=[dict(component=k,outerDegree=d,checks=P)for k in range(5)for d,P in [stats(k)]]),indent=2));return
 assert k is not None
 if args.part=='base':
  L=header(['OcticDirectShared'])
  for i,q in enumerate(C[k]):L.append(sliceDef(bt(k,i),q))
  L.append(f'def {npre}B{k}Data:Fin 10→List OuterSlice:=!['+','.join(bt(k,i)for i in range(10))+']')
  L.append(f'def {npre}B{k}Val {{K:Type*}} [CommSemiring K] (x:ℕ→K) (i:Fin 10):K:=outerValue {evalargs()} ({npre}B{k}Data i)')
  emit(L);return
 d,P=stats(k)
 if args.part=='pairs':
  L=header([f'{tpre}Weights',f'{tpre}B{k}'])
  L.append(f'def {pairname(k)}:List OuterSlicePair := ['+','.join([f'⟨{wt(j)},qDV{j}_{k}⟩'for j in range(8)]+[f'⟨{bt(k,i)},qDG{i}⟩'for i in range(10)]+(['⟨qDNeg,qDOne⟩']if k==t else []))+']')
  L.append(f'theorem {npre}C{k}_bound:outerBoundOK {d} {pairname(k)}=true:=by decide +kernel')
  emit(L);return
 def checkDecl(e):
  assert 0<=e<=d;v=P[e]
  return f'''theorem {npre}C{k}E{e}_check:
     checkProductListModZero (2^{v['bits']}) 10007 5 {D} {v['k']} {v['M']}
       (outerProductsAt {e} {pairname(k)})=true:=by decide +kernel
 #print axioms {npre}C{k}E{e}_check'''
 def groupMod(es):
  assert es and es==sorted(set(es))
  return f'{cmod(k)}E{es[0]}' if len(es)==1 else f'{cmod(k)}G'+('_'.join(map(str,es)))
 if args.part in ('check','check-group'):
  es=[args.degree] if args.part=='check' else list(map(int,args.degrees.split(',')))
  assert es and es==sorted(set(es)) and all(0<=e<=d for e in es)
  L=header([f'{cmod(k)}Pairs'])
  for e in es:L.append(checkDecl(e))
  emit(L);return
 assert args.part=='consumer'
 groups=[[i]for i in range(d+1)] if args.grouping is None else [list(map(int,z.split(',')))for z in args.grouping.split(';')]
 assert sorted(e for es in groups for e in es)==list(range(d+1))
 L=header([groupMod(es)for es in groups])
 for nm,arr in [('B',['2^'+str(q['bits'])for q in P]),('K',[str(q['k'])for q in P]),('M',[str(q['M'])for q in P])]:
  L.append(f'def {npre}C{k}{nm}:Fin {d+1}→ℕ:=!['+','.join(arr)+']')
 L.append(f'''theorem {npre}C{k}_checks:
     ∀ j:Fin {d+1},checkProductListModZero ({npre}C{k}B j) 10007 5 {D}
       ({npre}C{k}K j) ({npre}C{k}M j) (outerProductsAt j.val {pairname(k)})=true:=by
   intro j
   fin_cases j''')
 for e in range(d+1):L.append(f'  · exact {npre}C{k}E{e}_check')
 L.append(f'''theorem {npre}C{k}_relation {{K:Type*}} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
     (∑ j:Fin 8,{npre}WVal x j*qDVVal x j {k})+
       (∑ i:Fin 10,{npre}B{k}Val x i*qDGVal x i)={1 if k==t else 0}:=by
   have h:=outerProducts_value_zero hp 5 {D} (qDirectInner x) (qDirectOuter x) {pairname(k)} {d}
     {npre}C{k}B {npre}C{k}K {npre}C{k}M {npre}C{k}_bound {npre}C{k}_checks
   simp only [{pairname(k)},outerProductsValue] at h''')
 if k==t:L.append('  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h')
 L.append(f'  norm_num [{npre}WVal,{npre}WData,qDVVal,qDVData,{npre}B{k}Val,{npre}B{k}Data,qDGVal,qDGData,Fin.sum_univ_succ]\n  linear_combination h')
 L.append(f'#print axioms {npre}C{k}_relation')
 emit(L)
