from pathlib import Path
from sympy import Poly,symbols
from sympy.polys.agca.extensions import FiniteExtension
import json, time
from sympy import Rational,sympify
b,r=symbols('b r')
p=10111
bundle=json.loads(Path(__file__).with_suffix('.json').read_text())
data=bundle['projection']
G=Poly.from_list(data['gcd'],r,modulus=p)
u=Poly.from_list(data['zw'],r,modulus=p)
v=Poly.from_list(data['zt'],r,modulus=p)
assert u.gcd(v)==G
C=bundle['C']
for key,term in bundle['guards'].items():
    a=[[0]*(1+max(j for i,j,f in term)) for _ in range(1+max(i for i,j,f in term))]
    for i,j,c in term:
        c=Rational(c); a[i][j]=int(c.p)*pow(int(c.q),-1,p)%p
    C[key]=a
HP=sympify(bundle['high17'])
Sy={sym.name:sym for sym in HP.free_symbols}
q0=Sy['q']
HP=HP.subs({Sy['t']:0})
PN=Poly(HP,*sorted(HP.free_symbols,key=lambda x:x.name))
names=[x.name for x in PN.gens]
print('307 q polynomial high symbols',names,flush=True)
# A real affine zero must project to one of these components, regardless of degree loss.
result=[]; eliminated=[]; unresolved=[]
for q,e in G.factor_list()[1]:
    start=time.monotonic()
    D=FiniteExtension(q)
    sr=D.generator
    def evalue(coefs):
        # Polynomial division in GF(p)[r] before conversion avoids repeated extension operations.
        R=Poly.from_list(coefs[::-1],r,modulus=p).rem(q)
        return D.convert(R.as_expr())
    def trim(A):
        while A and not A[-1]: A.pop()
        return A
    def over(name): return trim([evalue(f) for f in C[name]])
    def qr(a,b):
        assert b
        a=a.copy()
        d=len(a)-len(b)
        if d<0:return [],a
        c=[D.zero]*(d+1)
        inv=D.one/b[-1]
        for i in range(d,-1,-1):
            u=a[i+len(b)-1]*inv
            c[i]=u
            if u:
                for j in range(len(b)-1): a[i+j]=a[i+j]-u*b[j]
        return trim(c),trim(a[:len(b)-1])
    def gcd(a,b):
        while b:a,b=b,qr(a,b)[1]
        if not a:return []
        return [x/a[-1] for x in a]
    polys=[over(n) for n in ('z','w','h17','guard')]
    a,c,h,g=polys
    print('286 extension',q.degree(),e,'b degrees',[len(u)-1 for u in polys],flush=True)
    F=gcd(gcd(a,c),h)
    if q.degree()%2==0 or len(F)<2:continue
    original=F
    def deriv(f):
        return trim([f[i]*D.convert(i) for i in range(1,len(f))])
    F=qr(F,gcd(F,deriv(F)))[0]
    def sub(A,B):
        z=[D.zero]*max(len(A),len(B))
        for i,a in enumerate(A):z[i]+=a
        for i,b in enumerate(B):z[i]-=b
        return trim(z)
    def mul(A,B):
        if not A or not B:return []
        z=[D.zero]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B): z[i+j]+=a*b
        return trim(z)
    def power(A,k):
        z=[D.one]
        while k:
            if k%2:z=qr(mul(z,A),F)[1]
            A=qr(mul(A,A),F)[1];k//=2
        return z
    u=[D.zero,D.one]
    c1=gcd(F,sub(power(u,p**q.degree()),u))
    c3=gcd(F,sub(power(u,p**(q.degree()*3)),u))
    if len(c3)<2:
        print('303 no odd b degree',q.degree(),q.as_expr(),flush=True);continue
    mix=[]
    for n in ('z','w','h17'):
        f=trim([evalue(cc) for cc in C[n]])
        rb=[evalue([j*cc[j] for j in range(1,len(cc))]) for cc in C[n]]
        mix.append((qr(deriv(f),c3)[1],qr(trim(rb),c3)[1]))
    norm=c3
    from itertools import combinations
    for (u,v),(a,c) in combinations(mix,2):
        norm=gcd(norm,sub(mul(u,c),mul(v,a)))
    print('305 r factor degree', q.degree(), 'factor constant',int(q.nth(0)),'odd degree counts',len(c1)-1,(len(c3)-len(c1))//3, flush=True)
    def ev(a,x):
        v=D.zero
        for c in reversed(a):v=v*x+c
        return v
    if len(c1)==2:
        b0=-c1[0]/c1[1]
        def vanish(poly):
            return not bool(ev(over(poly),b0))
        J=[[bool(ev(a,b0)),bool(ev(b,b0))] for a,b in mix]
        print('305 component zeros', [g for g in ('A','D','S','Lplus2A') if vanish(g)],
              'Jacobian nonzero masks',J,'b center',b0,flush=True)
        zeros=[g for g in ('A','D','S','Lplus2A') if vanish(g)]
        key=(q.degree(),int(q.nth(0)))
        if zeros!=['S']:
            unresolved.append((key,tuple(zeros)));continue

        def norm(c):
            c=Rational(c);return D.convert(int(c.p)*pow(int(c.q),-1,p)%p)
        def val(name):return ev(over(name),b0)
        l0=val('L')/val('A'); i0=val('I')/val('A')
        h0=val('Nh')/val('D'); k0=val('Nk')/val('D'); j0=val('Nj')/val('D')
        assert h0==norm(Rational(1,80))
        if k0!=norm(Rational(-1,40)):
            print('307 integral q excluded by z at S-only degree',q.degree(),flush=True)
            eliminated.append(key);continue
        q18=[norm(10)-15*l0,-norm(72)+6*sr+36*l0-2*i0,norm(120)-20*l0,norm(-64)]
        mapv={'b':b0,'r':sr,'l':l0,'i':i0,'HH0':h0,'KH0':k0,'JH0':j0,'Vh':val('Nv')/val('D')}
        jj=names.index('q'); q17=[D.zero]*(1+PN.degree(q0))
        for powers,c in PN.terms():
            c=norm(c)
            for t,h in enumerate(powers):
                if t!=jj and h:c*=mapv[names[t]]**h
            q17[powers[jj]]+=c
        common=gcd(q18,trim(q17))
        print('307 integral q specialization degree',q.degree(),'candidate gcd degree',len(common)-1,flush=True)


assert sorted(eliminated)==[(1,-1193),(1,3984),(3,-3152),(3,-349),(19,2970),(21,-632),(41,2096)]
assert sorted(unresolved)==[((3,3369),('A','D','S','Lplus2A')),((19,3145),('D','S'))]
print('308 verified seven S-only affine odd residue centers and both remaining multiple-guard centers')
