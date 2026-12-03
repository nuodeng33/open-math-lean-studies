"""The ordinary coefficient collision l=B supplies two simple moving-Y15 poles."""
from pathlib import Path
from math import comb
import json
from flint import nmod_poly
from d1_horizontal_upper import universal_rows
from d1_native_rur import F,p


def main(slope=0):
    C,raw=universal_rows(with_last=True,slope=slope)
    # epsilon=1/T6, T5=epsilon*V, g=G, t=T/epsilon and
    # B-l=epsilon*L. The five active columns below encode L,V,s,T,G.
    def layer(f,j):
        data={}
        for k,c in f.to_dict().items():
            w=-k[0]+k[1]-k[3]
            d=j-w
            if 0<=d<=k[8]:
                e=list(k);e[0]=d;e[6]+=e[8]-d;e[8]=0;e=tuple(e)
                data[e]=data.get(e,0)+c*comb(k[8],d)*(-1)**d
        return C.from_dict(data)
    weights=[-2,-1,-1,0,-1,-1]
    rows=[]
    for f,j in zip(raw,weights):
        for lower in range(-3,j):assert not layer(f,lower)
        rows.append(layer(f,j))
    assert [tuple(map(int,f.degrees()[:5])) for f in rows[:5]]==[
        (0,0,0,1,0),(1,0,0,0,0),(0,1,1,0,1),(0,2,2,0,0),(0,0,0,0,1)]
    assert all(sum(k0[:5])<=1 for k0 in rows[2].to_dict())
    assert all(sum(k0[:5])<=2 for k0 in rows[3].to_dict())
    doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    Y=doc['Y'];gamma=(7*Y[2]*Y[3]-8*Y[5])*pow(15,-1,p)%p
    B=Y[3]*pow(5,-1,p)%p
    x=gamma*pow((4*B-Y[3])%p,-1,p)%p
    A=(Y[2]+x)*pow(4,-1,p)%p;l=B;k=(Y[2]-3*A)*pow(2,-1,p)%p
    params=[A,B,k,l]+[Y[i] for i in range(4,18) if i!=5]
    def specialize(f):
        out={}
        for e,c in f.to_dict().items():
            cc=int(c.numerator)*pow(int(c.denominator),-1,p)%p
            for i,u in zip(e[5:],params):cc=cc*pow(u,int(i),p)%p
            out[e[:5]]=(out.get(e[:5],0)+cc)%p
        return out
    regs=list(map(specialize,rows))
    def val(row,z):
        ret=0
        for e,cc in regs[row].items():
            q=cc
            for i,u in zip(e,z):
                if i:q=q*u**int(i)
            ret+=q
        return ret
    def root_linear(i,j,z):
        z=z[:]; z[j]=0;c=val(i,z)
        z[j]=1
        return -c*pow((val(i,z)-c)%p,-1,p)%p
    z=[0]*5
    for i,j in ((0,3),(1,0),(4,4)):z[j]=root_linear(i,j,z)
    z[1]=root_linear(2,1,z);f0=z[1]
    z[2]=1;f1=(root_linear(2,1,z)-f0)%p
    vals=[]
    for s in (0,1,2):
        z[1]=f0+s*f1;z[2]=s;vals.append(val(3,z)%p)
    lc=(vals[0]-2*vals[1]+vals[2])*pow(2,-1,p)%p
    f=nmod_poly([vals[0],(vals[1]-vals[0]-lc)%p,lc],p)
    assert f.degree()==2 and f.gcd(f.derivative()).degree()==0
    F.m=f;S=F(nmod_poly([0,1],p));z=list(map(F,z));z[2]=S;z[1]=f0+f1*S
    assert all(not val(i,z) for i in range(5))
    for zz in [z[0],z[1],z[2],z[3],z[4],val(5,z)]:zz.inv()
    print("B=l special point: two simple angular solutions and independent simple Y15 poles.")


if __name__=='__main__':main()
