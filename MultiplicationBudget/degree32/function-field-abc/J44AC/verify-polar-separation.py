"""MF-25 J44AC: separation of every finite critical wall from nonproper values."""
from pathlib import Path
import hashlib,runpy
from flint import fmpq as Q, nmod_poly as NP, nmod_mat
if not __debug__: raise RuntimeError("enable assertions")
base=Path(__file__).resolve().parent.parent
src=next(p for p in (base/"J44AA"/"verify-joint-polar.py",base/"publishJ44AA"/"verify-joint-polar.py") if p.is_file())
assert hashlib.sha256(src.read_bytes()).hexdigest()=="802268872384a39c9c636bf90928fc66a7209ab6cba06e8b7d91712c6a6e8fee"
Z=runpy.run_path(str(src))
values,vs,c,tags,witness=(Z[k]for k in ("values","vs","c","tags","witness"))
def audit(key):
    pr,s0={"A":(65521,547),"B":(65539,15023),"C":(65521,42182)}[key]
    nums=[i*i%13-5 for i in range(1,28)]
    J0,J1,f=witness(key,nums)
    nums[25 if key=="C"else 26]=s0
    J=nmod_mat([[int(J0[i,j]+s0*J1[i,j])%pr for j in range(27)]for i in range(27)],pr)
    l,n=J.transpose().nullspace()
    assert n==1 and int(l[0,0])
    X=NP([0,1],pr)
    V=[X,X**2,X**4]
    L=[X**i for i in range(9)if i!=7]
    v=[Q(i)for i in nums]+[Q(0)]
    Y0=values(key,vs[:-1])[0]
    Y=NP([int(c(Y0,i)(*v))%pr for i in range(33)],pr)
    def pair(a,b=1):
        g=a*b
        return sum(int(l[i,0])*int(g[k])for i,k in enumerate(tags))%pr
    def gram(W,t=1):return nmod_mat([[pair(a*b,t)for a in W]for b in W],pr)
    T,T1,Y27=[int(Y[i]) for i in (30,29,27)]
    inv=lambda a:pow(int(a),-1,pr)
    v2=inv(2);j=(Y27*inv(3)-T*T1*inv(6))%pr
    m=[pair(X**i) for i in range(31)]
    assert m[3] and gram(V).det() and gram(L).det()
    def solve(H,r):
        Z=H.inv()*nmod_mat([[int(x)%pr] for x in r],pr)
        return [int(Z[k,0])for k in range(len(r))]
    def lin(W,r):
        return sum((w*int(z) for w,z in zip(W,r)),X*0)
    def proj(W,G):
        return G-lin(W,solve(gram(W),[pair(w,G)for w in W]))
    y5,y6,y8=[proj(V,X**i-X**3*(m[i]*inv(m[3])%pr))for i in (5,6,8)]
    def ip(vals):
        v=NP([],pr);g=NP([1],pr)
        for i,y in enumerate(vals):
            v+=g*((int(y)-int(v(i)))*inv(g(i))%pr)
            g*=X-i
        return v
    ell=NP([2*m[5]-m[3]*T,5*m[3]],pr)
    rhs=NP([-2*(m[8]+j*m[3]),-2*m[6]+T1*m[3]],pr)
    assert ell.gcd(rhs).degree()==0

    def cm(t):
        lt=int(ell(t));assert lt
        D=(y8+t*y6)*lt+y5*int(rhs(t))
        U=Y//(D*inv(lt));T=X**12
        for i in reversed(range(12)):
            T+=X**i*(int((U-T*T)[12+i])*v2%pr)
        return pair(D,D),int((U-T*T)[11])*pow(lt,6,pr)%pr
    r0,psi=map(ip,zip(*(cm(t)for t in range(13))))
    assert r0.degree()==4 and r0.gcd(psi).degree()==0
    print(key,'psi degree',psi.degree(),'gcd(r,psi)',r0.gcd(psi))
for key in 'ABC':audit(key)
print("PASS: each finite wall has the extra constant-pole guard; no existence claim.")
