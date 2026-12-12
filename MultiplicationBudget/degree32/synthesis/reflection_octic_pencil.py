"""A common octic initial system for both reflection pencils.
Exact supports and characteristic-zero elimination. All slots ascending.
"""
from reflection_free_rows import rows,fmpq_mpoly_ctx
from itertools import combinations
from math import gcd
from sympy import Matrix,sympify,groebner,symbols
ctx=fmpq_mpoly_ctx.get(('a','b','f','g','x','t','u','c','s','r','y','w','n','m','p','q','j','i','k','l')+tuple('y'+str(ii) for ii in range(21)))
a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,*labels=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
Y=[Z]*32+[O];Y[30]=y;Y[29]=w;Y[28]=m;Y[27]=n+7*y*w/8;Y[26]=q;Y[25]=p;Y[24]=i;Y[23]=j;Y[22]=k;Y[21]=l
Y[:21]=labels
D,C8,E=rows(Y,a+3*y/8,b+3*w/8,O,f,g,x,t,u,c,s,r)
def jets(pp,wt,k0=0):
    return ctx.from_dict({m:cc for m,cc in pp.to_dict().items() if sum(iv*jv for iv,jv in zip(m,wt,strict=True))==k0})
def low(pp,wt):
    return jets(pp,wt,min(sum(iv*jv for iv,jv in zip(m,wt)) for m in pp.monoms()))
wt=(1,1,1,1,0,0,0,0,1,1,1,1,2,2,3,3,4,4,5,5)+(6,)*21
Et=E[:]
for i1,i2,i3,mult in [(3,1,2,1),(7,5,6,2),(10,8,9,1)]:
    Et[i1]-=mult*(w*E[i2]+y*E[i3])/8
P1=[low(pp,wt) for pp in Et]


def rays(system):
    out=set()
    for rows in combinations(system,3):
        vv=tuple((-1)**j0*int(Matrix([r0[:j0]+r0[j0+1:] for r0 in rows]).det()) for j0 in range(4))
        g0=gcd(*vv)
        if not g0:
            continue
        for sign in [1,-1]:
            vec=tuple(ii*sign//g0 for ii in vv)
            if all(sum(ii*jj for ii,jj in zip(vec,rr))>=0 for rr in system):
                out.add(vec)
    return sorted(out)


def check_support(second):
    sys=[(1,0,0,0),(0,1,0,0),(0,0,1,0)]
    if second:
        sys+=[(6,1,-1,0),(3,0,2,-1),(7,0,0,-1)]
    else:
        sys+=[(0,0,0,1),(0,0,-1,2),(6,0,-1,0),(3,1,2,-1),(7,1,0,-1)]
    slots=[2,3,5,4,7,6,9,8,10,11]+list(range(32,11,-1))
    ret=set()
    for idx,pp in enumerate(Et):
        da=int(idx not in (2,6,9))
        db=int(idx not in (1,5,8))
        for mm in (pp-P1[idx]).monoms():
            rr=ss=0
            uu=mm[0]+mm[2]+mm[8]
            vv=mm[1]+mm[3]+mm[9]
            odd=vv
            for nn,missing in zip(mm[10:],slots,strict=True):
                if nn:
                    rr+=nn*missing
                    odd+=nn*(missing%2)
                    ss+=nn*(((missing+1)//2)%2 if second else missing%2)
            if second and odd!=db:
                assert odd>db
                continue
            ret.add((rr,ss,uu,vv,da,db))
    for sign in (1,-1):
        sep=(5*sign,sign,-sign,-sign)
        extr=rays(sys+[sep])
        assert len(extr)==(6 if second and sign<0 else 7)
        bad=[]
        for rr,ss,uu,vv,da,db in ret:
            exponent=(rr,ss,uu-da,vv-db)
            if da and db and sign<0:
                exponent=(rr-5,ss-1,uu,vv)
            mn=min(sum(ii*jj for ii,jj in zip(vec,exponent)) for vec in extr)
            if mn<0 or exponent==tuple(ii*exponent[1] for ii in (5,1,-1,-1)):
                bad.append(exponent)
        assert not bad
        print('Second pencil:',second,'sign:',sign,'rays:',len(extr),'strict support gaps verified.')

def coeff3(pp):
    return [pp.derivative(idx) for idx in (1,3,9)]


def cross(left,right):
    return [left[1]*right[2]-left[2]*right[1],
            left[2]*right[0]-left[0]*right[2],
            left[0]*right[1]-left[1]*right[0]]


def dot(left,right):
    return sum((aa*bb for aa,bb in zip(left,right,strict=True)),Z)


M=[coeff3(P1[idx]) for idx in (2,6,9)]
v0=cross(M[1],M[2])
mixed=(0,3,4,7,10)


def check_shape():
    for idx1,idx2,row in zip((1,5,8),(2,6,9),M):
        assert all(all(ex<=0 or jj in (4,5,6,7) for jj,ex in enumerate(vv.degrees())) for vv in row)
        assert P1[idx1]==dot([a,f,s],row) and P1[idx2]==dot([b,g,r],row)
    for idx in mixed:
        assert P1[idx].degrees()[12]==1
        for mm in P1[idx].monoms():
            assert mm[0]+mm[2]+mm[8]+mm[12]==mm[1]+mm[3]+mm[9]+mm[12]==1
            assert all(ex==0 or i0 in (0,1,2,3,4,5,6,7,8,9,12) for i0,ex in enumerate(mm))
    # Check that a pure mixed forcing is impossible even over the algebraic closure.
    q0,q4,q7,q10=[P1[ii].derivative(12) for ii in (0,4,7,10)]
    aa=q4.resultant(q7,7)
    bb=q4.resultant(q10,7)
    assert q0.gcd(aa.resultant(bb,5))==1


def equal_directions(pp):
    z1,z2,z3=v0
    return pp.compose(z1,z1,z2,z2,x,t,u,c,z3,z3,y,w,n,m,p,q,j,i,k,l,*labels)


def plane():
    # Apply only if both directions are proportional to v0. The eliminants
    # involving v0 still vanish when v0=0, checked separately below.
    linear=[equal_directions(P1[idx]) for idx in (4,7,10)]
    col0=[pp.subs({4:0,12:0}) for pp in linear]
    col1=[pp.derivative(12).subs({4:0}) for pp in linear]
    col2=[pp.derivative(12).derivative(4) for pp in linear]
    H0=120*v0[0]**2
    for pp,q0,q1,q2 in zip(linear,col0,col1,col2):
        assert pp==q0+q1*n+q2*(H0+n)*x
    det0=dot(col0,cross(col1,col2))
    assert equal_directions(P1[0])==(-(H0+n)*(x**2+6*x+6)+4*v0[1]**2)/6
    q3=equal_directions(P1[3])
    m5=equal_directions(P1[2])
    f3=q3*m5.derivative(6)-m5*q3.derivative(6)
    assert f3.degrees()[6]==0 and f3.degrees()[12]<=1 and f3.degrees()[4]<=4
    triples=list(zip(col1,col2,col0))
    ys=[]
    for j0 in range(3):
        nn,zz,dd=cross(triples[j0],triples[(j0+1)%3])
        z0=nn+H0*dd
        ys.append(zz**2+6*zz*z0+6*z0**2-4*v0[1]**2*dd*z0)
        if j0==0:
            reduced=f3.subs({12:0})*dd+f3.derivative(12)*nn
            extra=sum((ctx.from_dict({mm[:4]+(0,)+mm[5:]:cc})*zz**mm[4]*z0**(4-mm[4])
                       for mm,cc in reduced.to_dict().items()),Z)
    check=Z
    degs=[]
    for pp in ys+[extra]:
        for vv in (det0,pp):
            assert all(ex==0 or idx in (5,7) for idx,ex in enumerate(vv.degrees()))
        res=det0.resultant(pp,7)
        degs.append(res.total_degree())
        check=check.gcd(res)
    h3=3*t**3-6*t**2+9*t-4
    h6=12*t**6-48*t**5+95*t**4-104*t**3+78*t**2-36*t+7
    assert check==(h3*h6/36)**8
    print('Degrees',degs,'with common factor (h3*h6)^8 up to a scalar.')
    return [det0,*ys],[h3,h6]

def exceptional(polys,factors):
    import sympy as sp
    def Q0(pp):
        return sympify(str(pp).replace('^','**'))
    aa,bb,ff,gg,xx,tt,uu,cc,ss,rr,nn=symbols('a b f g x t u c s r n')
    centres=[-tt**2/2-tt-sp.Rational(5,6),
             -(12*tt**5-30*tt**4+50*tt**3-29*tt**2+87*tt+7)/35]
    for h0,centre in zip(factors,centres):
        H=Q0(h0)
        def cut(pp):
            return sp.expand(sp.rem(sp.expand(pp),H,tt))
        basis=groebner([H]+[Q0(vv) for vv in polys],cc,tt,domain=sp.QQ)
        assert basis.reduce((cc-centre)**2)[1]==0
        for vv in v0:
            assert cut(Q0(vv).subs(cc,centre))==0
        piv=2*centre+4
        assert sp.gcd(piv,H)==1
        def transform(pp,deg=2):
            p0=sp.expand(Q0(pp).subs(cc,centre))
            s0=-(40*tt-32)*aa+(tt**2+2*tt-sp.Rational(7,3))*ff
            p0=p0.subs({ss:s0/piv,rr:s0.subs({aa:bb,ff:gg})/piv},simultaneous=True)
            return cut(sp.cancel(p0*piv**deg))
        assert transform(P1[5],1)==transform(P1[6],1)==0
        MM=transform(P1[1],1)
        A0,A1=MM.coeff(aa),MM.coeff(ff)
        assert sp.expand(MM-aa*A0-ff*A1)==0
        lines=[]
        for idx in mixed:
            pp=transform(P1[idx])
            row=[pp.coeff(aa).coeff(bb),pp.coeff(aa).coeff(gg),pp.coeff(ff).coeff(gg),pp.coeff(nn)]
            assert sp.expand(pp-sum(vv*qq for vv,qq in zip(row,(aa*bb,aa*gg+bb*ff,ff*gg,nn))))==0
            lines.append(row)
        lines.append([2*A0,A1,0,0])
        matrix=Matrix(lines)
        minors=[cut(matrix[list(ids),:].det(method='berkowitz')) for ids in
                [(0,2,3,4),(0,1,2,3),(0,1,2,4),(0,2,3,5)]]
        assert list(groebner([H]+minors,uu,xx,tt,domain=sp.QQ))==[1]
        print('Exceptional factor degree',h0.total_degree(),': QQ unit ideal.')


if __name__=='__main__':
    check_support(False)
    check_support(True)
    check_shape()
    exceptional(*plane())
