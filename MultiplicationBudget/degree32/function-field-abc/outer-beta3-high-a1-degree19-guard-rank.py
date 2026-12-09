from pathlib import Path
from sympy import Poly,symbols
from sympy.polys.agca.extensions import FiniteExtension
import json, time
from sympy import Rational,sympify
b,r=symbols('b r')
p=10111
bundle=json.loads(Path(__file__).with_name('outer-beta3-high-a1-S-only-odd-residue.json').read_text())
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
Mraw=json.loads(Path(__file__).with_suffix('.json').read_text())
# A real affine zero must project to one of these components, regardless of degree loss.
result=[]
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
    if q.degree()!=19 or int(q.nth(0))!=3145:continue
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
        if zeros!=['S']:
            val=lambda n: ev(over(n),b0)
            print('309 multiple guard center',q.degree(),int(q.nth(0)),
                  'vanishing', [n for n in ('L','I','Nh','Nk','Nj','Nv') if not bool(val(n))],
                  'unit K,J,V leading direction',[(n,str(val(n))) for n in ('Nk','Nj','Nv') if bool(val(n))],flush=True)
            def mcoeff(term):
                z=D.zero
                for i,j,c in term:
                    c=Rational(c)
                    z+=D.convert(int(c.p)*pow(int(c.q),-1,p)%p)*b0**i*sr**j
                return z
            mat=[[mcoeff(f) for f in row] for row in Mraw]
            j0=0;piv=[]
            for k in range(5):
                hit=next((i for i in range(j0,4) if mat[i][k]),None)
                if hit is None:continue
                mat[j0],mat[hit]=mat[hit],mat[j0]
                row=mat[j0]; scale=D.one/row[k];row[:]=[v*scale for v in row]
                for i in range(4):
                    if i!=j0:
                        t=mat[i][k]
                        mat[i]=[u-t*v for u,v in zip(mat[i],row)]
                piv.append(k);j0+=1
            print('311 matrix at',q.degree(),'active columns',piv,flush=True)
            assert piv==[0,1,2] and len(c1)==2 and len(c3)==2
            if len(piv)==3 and 4 not in piv:
                col=next(i for i in range(4) if i not in piv)
                ker=[D.zero]*4
                ker[col]=D.one
                for i,pivcol in enumerate(piv):ker[pivcol]=-mat[i][col]
                print('311 kernel nonzero',[bool(c) for c in ker],'kernel',
                   [str(a) for a in ker],flush=True)
                if q.degree()==19:
                    scal=lambda k: D.convert(k)
                    def fr(n,m):return scal(n)/scal(m)
                    vals=lambda n: ev(over(n),b0)/ev(over('A'),b0)
                    l=vals('L'); iv=vals('I')
                    kh,hk,jh,vh=ker
                    cp=((36-6*l)*kh-6*hk+2*vh)/(80*kh)
                    def zFun(Q):return (80*Q*Q-240*Q+96-12*l)*kh-6*(2+l)*hk
                    assert kh and l+2 and zFun(cp)
                    print('312 pole high23 q determined; z leading nonzero',bool(zFun(cp)),
                      'l+2 unit',bool(l+2),flush=True)
                    # A constant correction vector plus a free parameter x times the rank-three kernel.
                    part=[D.zero]*4
                    for i,c in enumerate(piv):part[c]=-mat[i][4]
                    def add(a,b):
                        ret=[D.zero]*max(len(a),len(b))
                        for i,x in enumerate(a):ret[i]+=x
                        for i,x in enumerate(b):ret[i]+=x
                        return trim(ret)
                    def neg(a):return [-c for c in a]
                    def sub(a,b):return add(a,neg(b))
                    def mul(a,b):
                        if not a or not b:return []
                        ret=[D.zero]*(len(a)+len(b)-1)
                        for i,x in enumerate(a):
                            for j,y in enumerate(b):ret[i+j]+=x*y
                        return trim(ret)
                    def m(c,f):return trim([c*x for x in f])
                    def sm(*polys):
                        v=[]
                        for poly in polys:v=add(v,poly)
                        return v
                    T=[(-10+15*l)/(3*(l+2)),(72-6*sr-36*l+2*iv)/(3*(l+2)),
                        (-120+20*l)/(3*(l+2)),64/(3*(l+2))]
                    Cq=add([scal(-15),scal(36),scal(-20)],m(3,T))
                    def eval_eqs(H,K,J,V,kernel):
                        # When extracting the x coefficient remove the affine constants.
                        one=0 if kernel else 1
                        sigma=[scal(one)-80*H]
                        zpol=sm(mul(sigma,[D.zero,scal(3),scal(-1)]),
                                [(96-12*l)*H-6*(2+l)*K-fr(3*one,2)])
                        wpol=sm(mul(sigma,[fr(5,2),fr(-15,2),scal(5)]),
                             mul(T,[24*((l-1)*H+K)+fr(3*one,2),-fr(3,2)*sigma[0]]))
                        h17=sm(m(K-l*H,Cq),[D.zero,2*(iv*H-J)])
                        h23=sm([((36-6*l)*H-6*K+2*V)], [D.zero,sigma[0]])
                        return [zpol,wpol,h17,h23]
                    Z0=eval_eqs(*part,False); AX=eval_eqs(*ker,True)
                    from itertools import combinations
                    H=[]
                    for i,j in combinations(range(4),2):
                        c=sub(mul(Z0[i],AX[j]),mul(Z0[j],AX[i]))
                        H=gcd(H,c)
                    assert len(H)==1 and H[0]==D.one
                    print('312 bounded corrections reduce to determinant gcd degree',len(H)-1,
                          'coeffs',[str(x) for x in H],flush=True)
            continue
        def norm(c):
            c=Rational(c);return D.convert(int(c.p)*pow(int(c.q),-1,p)%p)
        def val(name):return ev(over(name),b0)
        l0=val('L')/val('A'); i0=val('I')/val('A')
        h0=val('Nh')/val('D'); k0=val('Nk')/val('D'); j0=val('Nj')/val('D')
        assert h0==norm(Rational(1,80))
        if k0!=norm(Rational(-1,40)):
            print('307 integral q excluded by z at S-only degree',q.degree(),flush=True)
            continue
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


assert 'H' in globals() and len(H)==1
print('312 degree-19 mixed guard odd residue excluded by exact rank, pole test, and all four high rows')
