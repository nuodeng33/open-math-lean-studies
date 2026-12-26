"""Recompute the Chapter 5 prefix chart at the second printed prime.
Only literal data are emitted. The Lean checker independently verifies
the inverse and the two rank bounds for each selected chart.
"""
from pathlib import Path
from hashlib import sha256
import sys,re,json,ast
sys.set_int_max_str_digits(0)
root=Path('src')
p257=root/'PrefixSecondPrime'
p257.mkdir(exist_ok=True)
cases=[(6,32,9),(7,44,9),(8,56,5),(9,72,6),(10,88,6),(11,108,6)]
def sha(p):return sha256(p.read_bytes()).hexdigest()
def matrix_inverse(a,p):
    n=len(a)
    m=[[t%p for t in row]+[int(j==i) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        k=next((k for k in range(j,n) if m[k][j]),None)
        if k is None:return None
        m[j],m[k]=m[k],m[j]
        inv=pow(m[j][j],-1,p)
        m[j]=[v*inv%p for v in m[j]]
        row=m[j]
        for k in range(n):
            b=m[k][j]
            if k==j or not b:continue
            m[k]=[(v-b*w)%p for v,w in zip(m[k],row)]
    return [r[n:] for r in m]
def terms(m,r,p):
    src=root/f'Witness{m}.lean'
    raw=src.read_text(encoding='utf8')
    s=[(name,expr) for name,expr in re.findall(r'^def (\w+) : T := (.*)$',raw,re.M)]
    assert s[0]==('TX','.x') and s[1]==('TOne','1') and s[-1][0]=='output'
    seed=1
    tags=[]
    def repl(mt):
        nonlocal seed
        old,idx=mt[1],mt[2]
        if idx=='some '+str(r):
            assert old=='0'
            return mt[0]
        seed=48271*seed%2147483647
        assert int(old)==seed%127,(old,seed%127)
        if idx!='none':tags.append(int(idx.split()[1]))
        return f'entry (({seed%p}, {idx}) : Key {r})'
    pat=r'entry \(\((\d+), (none|some \d+)\) : Key \d+\)'
    ret=[(name,re.sub(pat,repl,e)) for name,e in s]
    assert sorted(tags)==list(range(r)),tags
    return ret
def tree(s):
    def repl(mt):
        idx=mt[2]
        key='E'+mt[1]+'_'+('none' if idx=='none' else idx.split()[1])
        return key
    pat=r'entry \(\((\d+), (none|some \d+)\) : Key \d+\)'
    return [(n,ast.parse(re.sub(pat,repl,e).replace('(0 : T)','0'),mode='eval').body) for n,e in s[2:]]
def evaluate(code,r,x,major=False):
    z=(0,)*(r+1)
    d={'TX':(x,z),'TOne':(1,z)}
    def go(t):
        if isinstance(t,ast.Constant):
            assert t.value==0
            return 0,z
        if isinstance(t,ast.Name):
            if t.id in d:return d[t.id]
            assert t.id.startswith('E')
            n,j=t.id[1:].split('_')
            return int(n),tuple(int(str(i)==j) for i in range(r+1))
        assert isinstance(t,ast.BinOp),ast.dump(t)
        a,u=go(t.left)
        b,v=go(t.right)
        if type(t.op)==ast.Mult:return a*b,tuple(a*y+b*x for x,y in zip(u,v))
        if type(t.op)==ast.Add or major:return a+b,tuple(x+y for x,y in zip(u,v))
        assert type(t.op)==ast.Sub
        return a-b,tuple(x-y for x,y in zip(u,v))
    for name,term in code:d[name]=go(term)
    return list(d['output'][1])
def pack(row,w):
    x=0
    for v in reversed(row):
        assert 0<=v<1<<w
        x=(x<<w)+v
    return x
def compile_row(m,r,h,p):
    ss=terms(m,r,p)
    code=tree(ss)
    a=[evaluate(code,r,i) for i in range(r+1)]
    R=matrix_inverse(a,p)
    assert R is not None,(m,p,'singular selected columns')
    bits=7 if p==127 else 9
    major=sum(evaluate(code,r,r,True))*((1<<bits)-1)
    width=major.bit_length()+1
    q=[]
    for i,row in enumerate(a):
        quot=[]
        for j,col in enumerate(zip(*R)):
            t=sum(x*y for x,y in zip(row,col))-int(i==j)
            assert t%p==0
            quot.append(t//p+(1<<width))
        q.append(pack(quot,width+1))
    raw=[pack(row,bits) for row in R]
    if p==127:
        old=(root/f'Witness{m}Cert.lean').read_text(encoding='utf8')
        rows=re.search(r'rawInverseL : Array ℕ := #\[(.*?)\]',old,re.S)[1]
        assert raw==[int(v,0) for v in rows.split(',') if v.strip()]
        return
    label='Witness'+str(m)
    txt='import PrefixSecondPrime.Inverse\n\nopen MF25.DoubleOrbit.Chart\nnamespace MF25.PrefixFreedom.SecondPrime.'+label+'\n'
    txt+=f'abbrev T := Term {r+1}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    for name,e in ss:txt+=f'def {name} : T := {e}\n'
    for name,arr in [('raw',raw),('quotient',q)]:
        txt+=f'private def {name}Data : Array ℕ := #[\n'+',\n'.join('  '+hex(v) for v in arr)+'\n]\n'
        txt+=f'def {name}Value (i:Fin {r+1}) : ℕ := {name}Data.getD i.val 0\n'
    txt+=f'''
theorem inverse : Jac (ZMod 257) output * modR rawValue = 1 := by
  apply packed_inverse output {width} rawValue quotientValue
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

theorem ranks : PrimeRanks output {h} {r+1} {r+1-h} :=
  prime_ranks {h} inverse

#print axioms ranks
end MF25.PrefixFreedom.SecondPrime.{label}
'''
    dest=p257/(label+'.lean')
    if (Path('receipts')/('PrefixSecondPrime.'+label+'.json')).exists():assert dest.read_bytes()==txt.encode('utf8')
    else:dest.write_bytes(txt.encode('utf8'))
    print(label,width,len(txt),sha(dest),flush=True)
if __name__=='__main__':
 for m,r,h in cases:
    compile_row(m,r,h,127)
    compile_row(m,r,h,257)
