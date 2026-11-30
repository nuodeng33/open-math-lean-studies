"""Division-free normalized square16 circuit over F_65521; polynomial products in the fiber use the supplied modulus."""

class DAG:
    def __init__(self):self.ops=[];self.ids={}
    def node(self,op,*a):
        key=(op,*a)
        if key not in self.ids:self.ids[key]=len(self.ops);self.ops.append(key)
        return Expr(self,self.ids[key])
    def wrap(self,x):return x if isinstance(x,Expr) else self.node('k',int(x)%65521)

class Expr:
    def __init__(self,d,i):self.d=d;self.i=i
    def __neg__(self):return self*(-1)
    def __add__(self,o):
        o=self.d.wrap(o);ai=self.d.ops[self.i];bi=self.d.ops[o.i]
        if ai[0]=='k' and bi[0]=='k':return self.d.wrap(ai[1]+bi[1])
        if ai==('k',0):return o
        if bi==('k',0):return self
        return self.d.node('+',*sorted([self.i,o.i]))
    __radd__=__add__
    def __sub__(self,o):return self+(-self.d.wrap(o))
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        o=self.d.wrap(o);ai=self.d.ops[self.i];bi=self.d.ops[o.i]
        if ai[0]=='k' and bi[0]=='k':return self.d.wrap(ai[1]*bi[1])
        if ai[0]=='k':return o*self
        if bi==('k',0):return o
        if bi==('k',1):return self
        if bi[0]=='k':return self.d.node('s',self.i,bi[1])
        return self.d.node('*',*sorted([self.i,o.i]))
    __rmul__=__mul__

def active_graph(ops,outs):
    active=set(outs);refs=[0]*len(ops)
    for i in reversed(range(len(ops))):
        if i not in active:continue
        op,*args=ops[i];parents=args if op in ('+','*') else args[:1] if op=='s' else []
        for j in parents:active.add(j);refs[j]+=1
    for i in outs:refs[i]+=1
    return active,refs

def generate(S,R,prime=65521):
    g=DAG()
    a,b,u,z,K,V,n,r4=[g.node("x",j) for j in range(8)]
    h2=pow(2,-1,prime);h4=h2*h2%prime;h8=h4*h2%prime
    def at(f,i):return f[i] if 0<=i<len(f) else 0
    def cv(f,q,i):
        return sum((f[v]*q[i-v] for v in range(max(0,i-len(q)+1),min(i,len(f)-1)+1)),0)
    def mul(f,q):return [cv(f,q,i) for i in range(len(f)+len(q)-1)]
    def div(f,q):
        r=f.copy();quo=[0]*(len(f)-len(q)+1)
        for i in reversed(range(len(quo))):
            v=quo[i]=r[i+len(q)-1]
            for j,c in enumerate(q[:-1]):r[i+j]=r[i+j]-c*v
        return quo,r[:len(q)-1]
    y=[0,b,a,0,1];y2=mul(y,y);y3=mul(y,y2)
    Z,rem2=div(S,y2);D,rem1=div(S,y)
    T=div(S,y3)[1][-1];B=rem2[-1];M=rem1[-1]
    eta=h2*R[15];L=h2*div(mul(y,R),S)[1][-1]
    C=[0,0,0,D[7]-u*D[9]-z*D[10]+2*u*z,0,z,u,0,1]
    d=div(C,y)[1][-1];delta=C[3]+2*D[10]*D[9]-3*u*D[9]-3*z*D[10]+4*u*z
    psi=T*delta-d*d;K2=K*K;K3=K2*K;K4=K2*K2
    P=h4*T*T*K3+(T*M-h4*B*B)*K2-(B*eta+2*T*L)*K-eta*eta
    upper=[n*T-V*d-h2*B*K-eta,psi*V*V-P]
    un=[K*at(D,j)-n*at(Z,j)+V*at(C,j) for j in range(13)]
    J,E=div(mul(un,un),S)
    corr=[0,0,0,0,r4]
    for j,head in ((1,b),(2,a)):
        corr[j]=head*r4+h8*K3*(S[12+j]-4*head)-h2*E[12+j]-h2*K*R[12+j]
    hu=[K*z+at(corr,j) for j,z in enumerate(un)]
    sh=[h2*x for x in J];sh[0]=sh[0]+r4-h8*K3
    f={j:K3*R[j]-2*K2*cv(S,sh,j)-K*cv(sh,sh,j)+cv(hu,hu,j)
       for j in (12,10,9,8,7,6,5,3)}
    high=[f[j]-D[j]*f[12] for j in (10,9,7)]
    low=[K*(f[j]-C[j]*f[8]-(D[j]-D[8]*C[j])*f[12])+n*(Z[j]-C[j])*f[12] for j in (6,5,3)]
    outputs=[q.i for q in [*upper,*high,*low,K4]]
    return g.ops,outputs

def eval_base(ops,slots,values,h,jac=None):
    from flint import nmod_poly
    p=h.modulus();make=lambda n:nmod_poly([n],p)
    keep,refs=active_graph(ops,slots);vals={};ds={};zero=make(0)
    for ix,(op,i,*extra) in enumerate(ops):
        if ix not in keep:continue
        parents=[]
        if op=="x":v=values[i];dv=make(int(i==jac))
        elif op=="k":v=make(i);dv=zero
        elif op=="s":v=vals[i]*extra[0];dv=ds[i]*extra[0] if jac is not None else zero;parents=[i]
        else:
            j=extra[0];parents=[i,j]
            if op=="+":
                v=vals[i]+vals[j];dv=ds[i]+ds[j] if jac is not None else zero
            else:
                v=vals[i]*vals[j]%h;dv=(vals[i]*ds[j]+vals[j]*ds[i])%h if jac is not None else zero
        vals[ix]=v
        if jac is not None:ds[ix]=dv
        for v in parents:
            refs[v]-=1
            if not refs[v]:del vals[v];ds.pop(v,None)
    bank=vals if jac is None else ds
    return [bank[i] for i in slots]
