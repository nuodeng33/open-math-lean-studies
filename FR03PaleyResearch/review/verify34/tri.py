import numpy as np, importlib.util, sys
sys.argv=['x','87481','0.7','1']
spec=importlib.util.spec_from_file_location('n','num.py')
src=open('num.py').read().split('rng=np.random')[0]; exec(src)
p=87481; ch=chi_table(p); L=int(p**0.7); sp=np.sqrt(p)
inv2=(p+1)//2
cands=[[0,44461],[0,inv2],[0,inv2,(inv2*inv2)%p],[0,44461,(2*44461)%p],[0,inv2,(3*inv2)%p],[0,(p+1)//2,(p-1)//2+L]]
rng=np.random.default_rng(3)
for _ in range(12): cands.append([0,int(rng.integers(L,p)),int(rng.integers(L,p))])
best=0
for st in cands:
    lam,n=lam_union(ch,p,st,L); best=max(best,lam/sp); print(st,n,round(lam/sp,4))
print('best',best)
