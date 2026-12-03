"""Replay the 820 D1 points on the native h=0 special-fibre map.

Requires python-flint. Each modulus is treated as a squarefree etale
algebra. The discovery of the coordinate lists plays no role in the check.
"""
import json
from pathlib import Path
from flint import nmod_poly as Poly
from d1_chart import primitives,direction,conv

doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
p=doc["p"]
class F:
 def __init__(self,v):
  if isinstance(v,F):self.v=v.v
  elif isinstance(v,int):self.v=Poly([v%p],p)
  elif isinstance(v,Poly):self.v=v%F.m
  else:raise TypeError(type(v))
 def __add__(x,y):return F(x.v+F(y).v)
 __radd__=__add__
 def __neg__(x):return F(-x.v)
 def __sub__(x,y):return x+-F(y)
 def __rsub__(x,y):return F(y)-x
 def __mul__(x,y):return F(x.v*F(y).v)
 __rmul__=__mul__
 def inv(x):
  a,b,c=x.v.xgcd(F.m)
  if a.degree()!=0:raise ZeroDivisionError
  return F(b*pow(int(a[0]),-1,p))
 def __truediv__(x,y):return x*F(y).inv()
 def __rtruediv__(x,y):return F(y)*x.inv()
 def __bool__(x):return not x.v.is_zero()
 def __pow__(x,k):return F(x.v.pow_mod(k,F.m))
 def to_list(x):return list(map(int,x.v.coeffs()))
class J:
 def __init__(x,v,dv=0):
  if isinstance(v,J):x.v=v.v;x.d=v.d
  else:x.v=F(v);x.d=F(dv)
 def __add__(x,y):
  y=J(y);return J(x.v+y.v,x.d+y.d)
 __radd__=__add__
 def __neg__(x):return J(-x.v,-x.d)
 def __sub__(x,y):return x+-J(y)
 def __rsub__(x,y):return J(y)-x
 def __mul__(x,y):
  y=J(y);return J(x.v*y.v,x.d*y.v+x.v*y.d)
 __rmul__=__mul__
 def __truediv__(x,y):
  y=J(y);iv=y.v.inv();v=x.v*iv;return J(v,(x.d-v*y.d)*iv)
 def __rtruediv__(x,y):return J(y)/x
 def __bool__(x):return bool(x.v) or bool(x.d)
def det(m):
 n=len(m);v=F(1)
 for i in range(n):
  j=next((j for j in range(i,n) if m[j][i]),None)
  if j is None:return F(0)
  if i!=j:m[i],m[j]=m[j],m[i];v=-v
  d=m[i][i];v*=d
  for j in range(i+1,n):
   k=m[j][i]/d
   m[j]=[a-k*b for a,b in zip(m[j],m[i])]
 return v

def add(*args):
    return [sum((q[i] for q in args if i<len(q)),0) for i in range(max(map(len,args)))]

def sc(a,f):
    return [a*c for c in f]

def native(params):
    A,B,s,chi,c2,c1,t=params[:7]
    c=[t,c1,c2,chi,s,B,A,0,1]
    m=[0]*13
    for i,v in zip((10,9,8,6,5,4,3,2,1,0),params[7:17]):m[i]=v
    m[12]=1;m[7]=chi+A*m[9]+B*m[10]-2*A*B
    q,u4,u2,u1=params[17:21]
    u=add(sc(q,c),[0,u1,u2,0,u4])
    s4,s2,s1,s0,d,b,r4,r2,r1,r0=params[21:]
    head=conv(c,add(conv(m,m),sc(-1,conv(u,u))))
    tail=add(conv([s0,s1,s2,0,s4],add(m,u)),sc(d,conv(c,u)),sc(b,c),[r0,r1,r2,0,r4])
    return [head[i] if i>=17 or i==15 else tail[i] for i in range(31)]

def check(horizontal=False, certificate=None, slope=0, expected_count=None):
    doc=certificate or json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    if horizontal and certificate is None:
        doc=json.loads(Path(__file__).with_name("d1-40-rur.json").read_text())
    assert p==65521
    Y=doc['Y']
    product=Poly([1],p)
    degrees=[]
    for entry in doc['entries']:
        f=Poly(entry['modulus'],p)
        assert f[f.degree()]==1 and f.gcd(f.derivative()).degree()==0
        assert product.gcd(f).degree()==0
        product*=f;F.m=f
        x=F(doc["fixed_x"]) if horizontal else F(Poly([0,1],p))
        v=[F(Poly(c,p)) for c in entry['coordinates']]
        s,c2,c1,t,g=v
        r=[x]+v
        y=list(map(F,Y))
        C,D,g2,g1,theta,w,q,high=primitives(y,x,*v[:4],slope=slope)
        low,K,r7,V=direction(C,D,g2,g1,g,theta,q,slope=slope)
        assert not any((high[:2] if horizontal else high)+low+[r7,K[3]]+K[5:])
        assert theta.inv() and w.inv() and q.inv()
        G=[g,g1,g2,0,1]
        Cold=add(C,sc(2*q,G));C2=add(C,V)
        mu=C2[0]-Cold[0]
        U=sc(q,add(C2,[-mu]))
        M=add(D,sc(-q,C2))
        # G*D' = Cold*C2+theta*x^10 + E', E' in <1,x,x²,x⁴>.
        rest=add(conv(G,D),sc(-1,conv(Cold,C2)),[0]*9+[-slope*theta,-theta])
        assert all(not a for i,a in enumerate(rest) if i not in (0,1,2,4))
        correction=sc(1/theta,add(sc(-1,rest),sc(mu*q,G)))
        small=add(U,sc(-q,Cold))
        assert all(not a for i,a in enumerate(small) if i not in (1,2,4))
        base=[Cold[i] for i in (6,5,4,3,2,1,0)]+[M[i] for i in (10,9,8,6,5,4,3,2,1,0)]
        base += [q,small[4],small[2],small[1]]+[G[i]/theta for i in (4,2,1,0)]
        base += [-1/(q*theta),-mu/theta]+[correction[i] for i in (4,2,1,0)]
        if horizontal:
            # T6 is the separating coordinate across this squarefree block.
            _,tau=trim_horizontal(y,C)
            assert not tau[6]-F(Poly([0,1],p))
        # All 31 native equations, 15 general high targets and the actual
        # ten-coordinate unit source for the escaping bottom readout.
        def native_map(z):
            out=native(z)
            if horizontal:
                out[15]=4*z[0]-out[30]
            return out
        values=native_map(base)
        for i,vv in enumerate(values):
            expected=y[32-i] if i>=17 or i==15 else F(int(i==10)+slope*int(i==9))
            if horizontal and i==15:expected=x
            assert not vv-expected
        columns=[]
        for j in range(31):
            out=native_map([J(vv,int(i==j)) for i,vv in enumerate(base)])
            columns.append([vv.d for vv in out])
        det(columns).inv()
        degrees.append(f.degree())
        print('native 31-row simple block',f.degree(),flush=True)
    assert sum(degrees)==((40 if horizontal else 820) if expected_count is None else expected_count)
    print('Certified distinct geometric points:',sum(degrees))

def trim_horizontal(y,c):
    from d1_chart import trim_series
    return trim_series(y,c[::-1],7)

if __name__=='__main__':
    check()
    check(True)
