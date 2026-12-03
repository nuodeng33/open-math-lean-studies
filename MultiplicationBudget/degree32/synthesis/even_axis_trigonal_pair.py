"""Two cubic-pencil resultants for the complete (a,b)=(2,3) slice."""
from functools import reduce
from math import lcm
from flint import fmpq, fmpz_mpoly_ctx, fmpz_poly, nmod_mpoly_ctx, nmod_poly
from even_axis_trigonal import rows, cleared

PRIME = 65521
EXCEPTIONAL = ((13,4), (3089,-460,800),
               (-723755,-1408639,749380,-162080,38400))


def family():
    ring,_,source=rows()
    reduced=[h.subs({3:2,2:3}) for h in source]
    head=4*ring.gen(9)+13
    for i,j in ((1,0),(7,6),(8,8),(2,4)):
        den=reduced[i].derivative(j)
        num=-reduced[i].subs({j:0})
        assert den*ring.gen(j)==num+reduced[i]
        common=den.gcd(num)
        den,num=den//common,num//common
        test=den
        while not test%head:
            test//=head
        assert test.is_constant() and test
        tmp=[]
        for h in reduced:
            h=cleared(h,j,num,den)
            while h and not h%head:
                h//=head
            tmp.append(h)
        reduced=tmp
    m=reduced[9].derivative(5)
    n=-reduced[9].subs({5:0})
    assert reduced[9]==m*ring.gen(5)-n
    assert m.degrees()[10]==n.degrees()[10]==1 and m.gcd(n).is_constant()
    quartic=sum(v*ring.gen(9)**i for i,v in enumerate(EXCEPTIONAL[2]))
    assert m.resultant(n,10)==fmpq(12167,16777216)*quartic
    plane=[]
    for i in (0,3,4):
        h=cleared(reduced[i],5,n,m)
        while h and not h%head:
            h//=head
        plane.append(h)
    return source,reduced,plane,m,n,head


def univariate(z,p):
    co=[0]*(int(z.degrees()[0])+1)
    for (s,k,c),v in z.to_dict().items():
        assert not k and not c
        co[s]=int(v)
    return nmod_poly(co,p) if p else fmpz_poly(co)


def pencil(p=None):
    _,_,fs,d,_,hd=family()
    ring=nmod_mpoly_ctx.get(('s','k','c'),p) if p else fmpz_mpoly_ctx.get(('s','k','c'))
    def convert(z):
        den=lcm(*(int(v.denominator) for v in z.to_dict().values()))
        tab={(m[9],m[10],m[1]):int(v*den) for m,v in z.to_dict().items()}
        zz=fmpz_mpoly_ctx.get(('s','k','c')).from_dict(tab).primitive()[1]
        return ring.from_dict({i:int(c)%p for i,c in zz.to_dict().items()}) if p else zz
    def primitive(h):
        if p:return h*pow(int(h.leading_coefficient()),-1,p)
        return h.primitive()[1]
    F,B,G=map(convert,fs)
    d,head=convert(d),convert(hd)
    pens=[]
    for i in range(4):
        h=primitive(F.resultant(B+i*G,2))
        assert h.degrees()==(57,17,0)
        for g,m in ((d,2),(head,8)):
            for _ in range(m):
                assert not h%g
                h//=g
            assert h%g
        assert h.degrees()==(45,15,0)
        pens.append(primitive(h))
    return ring,(F,B,G),pens,d,head


def scalar_part(p=None):
    ring,raw,pens,d,head=pencil(p)
    def normalize(h):
        return h*pow(int(h.leading_coefficient()),-1,p) if p else h//h.content()
    pp=pens[0]
    ns=[normalize(univariate(pp.resultant(h,1),p)) for h in pens[1:3]]
    assert [h.degree() for h in ns]==[891,891]
    common=ns[0].gcd(ns[1])
    assert common.degree()==423
    good=common
    make=(lambda a:nmod_poly(a,p)) if p else fmpz_poly
    for coeffs,power in zip(EXCEPTIONAL,(63,9,36)):
        g=make(list(coeffs))
        q,r=divmod(good,g**power)
        assert not r
        good=q
        assert not good.gcd(g).degree()
    assert good.degree()==198 and not good.gcd(good.derivative()).degree()
    return ring,raw,pens,d,good


def exceptional_fields():
    import sympy as S
    s,k,c,e=S.symbols('s k c e')
    source,reduced,_,md,num,_=family()
    ring,raw,pens,d,head=pencil()
    for coeffs in EXCEPTIONAL[1:]:
        phi=S.Poly(sum(x*s**j for j,x in enumerate(coeffs)),s)
        assert phi.is_irreducible
        K=S.QQ.alg_field_from_poly(phi,alias='w')
        pw=[K.unit**i for i in range(60)]
        def in_k(z):
            dic={}
            for (i,j,l),v in z.to_dict().items():
                assert l==0
                dic[(j,)]=dic.get((j,),K.zero)+int(v)*pw[i]
            return S.Poly.from_dict(dic,k,domain=K)
        g=reduce(lambda a,b:a.gcd(b),map(in_k,pens))
        if phi.degree()==2:
            assert g.degree()==0
            continue
        assert g==in_k(d).monic()**6
        def native_at(z,kval,keep_c_e):
            dic={}
            for mon,v in z.to_dict().items():
                val=S.QQ(int(v.numerator),int(v.denominator))*pw[mon[9]]*kval**int(mon[10])
                idx=(mon[1],mon[5])
                dic[idx]=dic.get(idx,K.zero)+val
            return S.Poly.from_dict(dic,c,e,domain=K) if keep_c_e else dic[(0,0)]
        linear=in_k(d).rep.to_list()
        kval=-linear[1]/linear[0]
        assert native_at(md,kval,False)==native_at(num,kval,False)==K.zero
        F,B,G=(native_at(reduced[i],kval,True) for i in (0,3,4))
        assert reduce(lambda a,b:a.gcd(b),[F.resultant(B+j*G) for j in range(4)]).degree()==0
    h=[z.subs({3:2,2:3,9:-fmpq(13,4)}) for z in source]
    for i,j in ((1,10),(7,6)):
        d=h[i].derivative(j)
        assert d.is_constant() and d
        v=-h[i].subs({j:0})/d.leading_coefficient()
        xs=list(h[i].context().gens());xs[j]=v
        h=[z.compose(*xs) for z in h]
    assert h[8].degrees()[5]==h[9].degrees()[5]==1
    q=h[8].derivative(5)*h[9]-h[9].derivative(5)*h[8]
    assert q and q.is_constant()


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--rational',action='store_true',help='run the two integer resultants')
    args=parser.parse_args()
    exceptional_fields()
    *_, points = scalar_part(None if args.rational else PRIME)
    if args.rational:
        from even_axis_trigonal_arithmetic import verify
        verify(points)
    print('Exact exceptional fibers empty; pencil gcd degrees 891, 423, 198.')
