
import itertools, math
def leg(p):
    s=[-1]*p; s[0]=0
    for x in range(1,p): s[x*x%p]=1
    return s
out=[]
for p in [11,13,19,23]:
    c=leg(p)
    for Lb in range(1,min(6,(p-1)//2)+1):
        T={}
        for a in range(p):
            for d in range(p):
                t=0
                for i1 in range(Lb):
                  for i2 in range(Lb):
                    for j1 in range(Lb):
                      for j2 in range(Lb):
                        t+=c[(a+i1-d*j1)%p]*c[(a+i2-d*j1)%p]*c[(a+i1-d*j2)%p]*c[(a+i2-d*j2)%p]
                T[(a,d)]=t
        tot=sum(T.values()); F=Lb*Lb*(p*p-p)+Lb*Lb*(Lb-1)*(p-1)**2+Lb*Lb*(Lb-1)*(p*p-2*p)+Lb*Lb*(Lb-1)**2
        bnd=2*Lb**3*p+3*Lb**4*math.sqrt(p)
        mb=max(sum(T[(a,d)] for a in range(p)) for d in range(1,p)); mc=max(sum(T[(a,d)] for d in range(p)) for a in range(p))
        minT=min(T.values())
        out.append((p,Lb,tot==F,tot<=2*Lb**3*p*p+Lb**4,mb<=bnd,mc<=bnd,minT>=Lb*(Lb-1)**2))
bad=[o for o in out if not all(o[2:])]
print(len(out),"cases; failures:",bad)
