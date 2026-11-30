"""Implicitly solve the three triangular angular heads; extract the remaining initial polynomials."""
from chart import *
from flint import fmpq


class Project:
    def __init__(self,mode):
        fs,n,depth=form();self.sources=n;self.mode=mode
        if mode=='universal':
            self.r=fmpq_mpoly_ctx.get(('K','l','invK',*n[6:]));t=self.r.gens();coeff={name:v for name,v in zip(n[6:],t[3:])}
        else:
            sample=json.loads((here/'data'/'sample.json').read_text());self.r=fmpq_mpoly_ctx.get(('K','l','invK'));coeff={'a':fmpq(2),**{f'S{i}':fmpq(v) for i,v in enumerate(sample['S'][:15])},**{f'R{i}':fmpq(v) for i,v in enumerate(sample['R']) if i>=5}}
        self.K,self.l,self.I=self.r.gens()[:3];self.one=self.r.constant(1);self.z=self.r.constant(0);self.rel=self.K*self.I-1;self.eq=[];self.depth=depth
        for f in fs:
            if mode!='universal':f=f.subs(coeff)
            groups={}
            for m,c in f.to_dict().items():
                key=tuple(int(m[i]) for i in (5,1,2,4));mon=(int(m[0]),int(m[3]),0,*tuple(map(int,m[6:]))) if mode=='universal' else (int(m[0]),int(m[3]),0);groups.setdefault(key,{})[mon]=c
            self.eq.append({k:self.r.from_dict(v) for k,v in groups.items()})
    def eval(self,series,n,ind):
        powcache={(0,0,0):[self.one]+[self.z]*n}
        def power(exp):
            if exp not in powcache:
                j=next(i for i,g in enumerate(exp) if g);parent=list(exp);parent[j]-=1;last=power(tuple(parent));x=series[j];out=[]
                for k in range(n+1):out.append(sum((v*last[k-i] for i,v in enumerate(x[:k+1]) if v and last[k-i]),self.z)%self.rel)
                powcache[exp]=out
            return powcache[exp]
        val=[]
        for j in ind:
            v=self.z
            for (order,*exp),c in self.eq[j].items():
                if order<=n:v+=power(tuple(exp))[n-order]*c
            val.append(v%self.rel)
        return val
    def solve(self,N):
        r=self.r;I=self.I;K=self.K;s=[[],[],[]];res=[[],[],[]];t0=__import__('time').perf_counter()
        for n in range(N+1):
            for row,z,pivot in [(2,0,(-I*I/2)),(0,1,(-I/2)),(1,2,(-I/2))]:
                # First-interpolation centres do not change lower unknown coefficients.
                v=self.eval(s,n,[row])[0];s[z].append((-v*pivot)%self.rel)
            chk=self.eval(s,n,[2,0,1,3,4,5]);assert not any(chk[:3]);
            for j,v in enumerate(chk[3:]):res[j].append(v)
            print(n,[(len(v),v.degrees()[:3]) if v else 0 for v in chk[3:]],round(__import__('time').perf_counter()-t0,2),flush=True)
        return s,res
