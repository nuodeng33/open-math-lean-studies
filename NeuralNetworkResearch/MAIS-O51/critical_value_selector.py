"""O51 finite stationary-value systems (rational parameters).
Exact root comparisons via libz3; resource-limited calls may report unknown.
The mathematical complete alternative is real-algebraic root isolation and
feasibility, e.g. the saturated elimination ideal in FINITE-ROOT-PHASE-DIAGRAM.md.
"""
import argparse, ctypes as ct, ctypes.util, json
import sympy as sp
from verify_stationary_selector import chambers, t,h,k,q,I, X
R=sp.Rational
z=sp.Symbol('z',real=True)
w=sp.Symbol('w',real=True)

def smt(e):
    e=sp.sympify(e)
    if e.is_Integer:
        n=int(e);return str(n) if n>=0 else f'(- {-n})'
    if e.is_Rational:return f'(/ {smt(e.p)} {smt(e.q)})'
    if e.is_Symbol:return str(e)
    if e.is_Add:return '(+ '+' '.join(map(smt,e.args))+')'
    if e.is_Mul:return '(* '+' '.join(map(smt,e.args))+')'
    if e.is_Pow:return '(^ '+smt(e.args[0])+' '+smt(e.args[1])+')'
    raise TypeError(e)

def rel(op,f):
    # Factor an exact polynomial; clearing denominators multiplies by a
    # positive integer and does not reverse an inequality.
    f=sp.Poly(f,t,h,k,z).clear_denoms()[1].as_expr()
    return '('+op+' '+smt(sp.factor(f))+' 0)'

def system(ii,qq,ll=None,mode='phase',balanced=False):
    v=qq/3-qq*qq/4;B=min(1,ii)*v;K=(1+ii)*qq/3-B
    for tag,P0,Q0,guards in chambers():
        side,j,l=tag
        if j==l==3:continue # both rows fully affine, cannot compete at positive penalty
        if balanced and side==1:continue
        if balanced and j!=l:continue # t=1,h=k is sufficient by unique bias minimization
        P=sp.expand(P0.subs({I:ii,q:qq}));Q=sp.expand(Q0.subs({I:ii,q:qq}))
        if mode=='phase':N=P**2;D=24*t*(Q+48*ll*t**3)
        else:N=P**2-24*K*t*Q;D=1152*K*t**4
        pol=[N-z*D]+[sp.diff(N,x)-z*sp.diff(D,x) for x in X]
        cond=[t,P,D,h+1,k+t]
        if balanced:
            sub={t:1,k:h}
            # All three derivatives are checked, not only tangential ones.
            pol=[f.subs(sub,simultaneous=True) for f in pol]
            cond=[f.subs(sub,simultaneous=True) for f in cond]
            guards=[f.subs(sub,simultaneous=True) for f in guards]
        clauses=[rel('=',f) for f in pol]+[rel('>',f) for f in cond]+[rel('>=',f) for f in guards]
        if balanced:clauses+=['(= t 1)','(= k h)']
        yield tag,clauses

def lib():
    name=ctypes.util.find_library('z3') or 'libz3.so.4'
    L=ct.CDLL(name);ptr=ct.c_void_p
    for n,args,rest in [('Z3_mk_config',[],ptr),('Z3_mk_context',[ptr],ptr),('Z3_del_context',[ptr],None),('Z3_del_config',[ptr],None),('Z3_eval_smtlib2_string',[ptr,ct.c_char_p],ct.c_char_p)]:
        f=getattr(L,n);f.argtypes=args;f.restype=rest
    return L

def getvalue(text):
    # Only get-value of one declared scalar z is requested. Preserve the
    # exact SMT-LIB numeral or root-obj, never use its decimal approximation.
    text=text.strip();assert text.startswith('((z ') and text.endswith('))'),text
    return text[4:-2].strip()

def query(clauses,extra,timeout):
    L=lib();cfg=L.Z3_mk_config();ctx=L.Z3_mk_context(cfg);L.Z3_del_config(cfg)
    try:
        def cmd(s):return L.Z3_eval_smtlib2_string(ctx,s.encode()).decode().strip()
        txt='(set-logic QF_NRA)\n(set-option :pp.decimal false)\n(set-option :timeout '+str(timeout)+')\n'+'\n'.join('(declare-const '+v+' Real)' for v in ('t','h','k','z'))
        txt+='\n'+'\n'.join('(assert '+c+')' for c in clauses+extra)
        v=cmd(txt+'\n(check-sat-using qfnra-nlsat)')
        if v=='sat':return v,getvalue(cmd('(get-value (z))'))
        return v,None
    finally:L.Z3_del_context(ctx)

def local_endpoint(ii,qq,timeout):
    # q in (0,1); the unique root h in (0,q/2) determines H_-(S).
    S=1-qq;mu=qq/2;v=qq/3-qq*qq/4;B=min(1,ii)*v;J=max(1,ii)
    H=qq*v+qq*(h-mu)**2/4+S*S*h*h+S*qq*h**3/3
    expr=(B-J*H)/2
    eq0=S*qq*h*h+(qq/2+2*S*S)*h-qq*qq/4
    clauses=[rel('=',eq0),rel('>',h),rel('>',mu-h),rel('=',z-expr),rel('>',z)]
    status,vv=query(clauses,[],timeout)
    if status=='unsat':return '0'
    if status=='sat':return vv
    return None

def greatest(systems,base,timeout):
    current=base;improvements=0
    # Every strict improvement is a member of a finite set of critical
    # values. With an exact complete feasibility solver the loop terminates.
    # Finite resource limits do NOT imply absence of a root.
    while True:
        missing=[];improved=False
        for tag,clauses in systems:
            status,v=query(clauses,['(> z '+current+')'],timeout)
            if status=='sat':
                current=v;improvements+=1;improved=True;break
            if status!='unsat':missing.append(tag)
        if improved:continue
        if missing:return dict(status='unknown',certified_lower=current,unresolved=missing,improvements=improvements)
        return dict(status='exact',value=current,improvements=improvements)

def membership(systems,value,cond,timeout):
    unknown=[]
    for tag,clauses in systems:
        status,v=query(clauses,['(= z '+value+')']+cond,timeout)
        if status=='sat':return 'yes'
        if status!='unsat':unknown.append(tag)
    return 'unknown' if unknown else 'no'

def classify(ii,qq,ll,timeout=1000,balanced=False):
    v=qq/3-qq*qq/4;B=min(1,ii)*v;K=(1+ii)*qq/3-B
    # Strict pure bound with all signs and biases covered (see WEIGHTED-BOUNDARY).
    if ll>=B:return dict(status='exact',value=smt(K),phase=['pure'],method='variance rigidity',pure_loss=str(B))
    systems=list(system(ii,qq,ll,balanced=balanced))
    if balanced:
        # Restricted mixed stationary test: does not certify full phase.
        # Pure baseline still supplies the comparison cutoff.
        ans=greatest(systems,smt(K),timeout);ans['scope']='balanced only';return ans
    ans=greatest(systems,smt(K),timeout)
    if ans['status']!='exact':return ans
    value=ans['value'];ps=query(['(= z '+value+')'],['(= z '+smt(K)+')'],timeout)[0];ans['pure']={'sat':'yes','unsat':'no'}.get(ps,'unknown')
    ans['balanced']=membership(systems,value,['(= t 1)'],timeout)
    ans['tilted_t_lt_1']=membership(systems,value,['(< t 1)'],timeout)
    ans['tilted_t_gt_1']=membership(systems,value,['(> t 1)'],timeout)
    return ans

def threshold(ii,qq,timeout=1000,balanced=False):
    base=local_endpoint(ii,qq,timeout)
    if base is None:return dict(status='unknown',reason='local root query failed')
    if balanced:base='0' # restricted mixed candidates, not local pure endpoint
    systems=list(system(ii,qq,mode='threshold',balanced=balanced))
    ans=greatest(systems,base,timeout);ans['local_endpoint']=base
    if balanced:ans['scope']='balanced stationary values only';return ans
    if ans['status']=='exact':
        ans['mixed_tie']=membership(systems,ans['value'],['(> z 0)'],timeout)
    return ans

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['phase','threshold']);p.add_argument('importance',type=R);p.add_argument('sparsity',type=R);p.add_argument('penalty',type=R,nargs='?');p.add_argument('--timeout-ms',type=int,default=1000);p.add_argument('--balanced-only',action='store_true');a=p.parse_args()
    assert a.importance>0 and 0<a.sparsity<1 and a.timeout_ms>0
    if a.mode=='phase':
        assert a.penalty is not None and a.penalty>0
        r=classify(a.importance,1-a.sparsity,a.penalty,a.timeout_ms,a.balanced_only)
    else:r=threshold(a.importance,1-a.sparsity,a.timeout_ms,a.balanced_only)
    print(json.dumps(r,indent=2))
if __name__=='__main__':main()
