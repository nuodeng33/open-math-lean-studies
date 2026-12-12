"""Three ordinary real signs via a common C wall and B fold.
All root/field tests are exact. Run from the synthesis folder.
"""
import math
from flint import nmod_mat, fmpz_mat, nmod_poly as poly
from ac_transverse_signs import lift, Q
from c_wall_duals import WITNESS, data, boundary, red, candidate
from tail_signs import add, mul, scale, coef, b_output, src
from c_norm_filter import interpolate


def cross(tt,h):
    C,M,_=data(tt)
    A=C[6]
    L=[0,0,A/2,0,1]
    Y0=mul(C,mul(M,M))
    K=scale(-1,mul(C,mul(L,L)))
    J=scale(-2,mul(C,mul([0,1],L)))
    def trial(k,j):
        return lift(add(Y0,scale(k,K),scale(j,J)),h)[0]
    p=trial(0,0)
    a,b=[i-j for i,j in zip(trial(1,0),p)]
    c,d=[i-j for i,j in zip(trial(0,1),p)]
    det=a*d-b*c
    if not det:return None
    k=(p[1]*c-p[0]*d)/det
    j=(p[0]*b-p[1]*a)/det
    assert not any(trial(k,j))
    return k,j,det
tt=list(map(Q,WITNESS))

p=101


def makepair(tt,h,beta,q):
    k,j,_=cross(tt,h)
    A,B=tt[:2]
    c,m,_=data(tt)
    f=add(scale(k,mul([0,0,A/2,0,1],[0,0,A/2,0,1])),[0,0,j*j/k,0,0],scale(2*j,[0,0,0,A/2,0,1]),scale(-k,c))
    assert coef(f,6)==0
    Cc=tt[:17]+[0,coef(f,5)/2,coef(f,3)/2,0,-k,-coef(f,4),-coef(f,2),-coef(f,1),-coef(f,0),beta,0,0,0,0]
    Cc=list(map(Q,Cc))
    Bb=tt[:17]+[0,q,q*A/2,q*(j/k),0,0,0,0,beta,0,-beta*q,-beta*q*A/2,-beta*q*(j/k),0]
    return list(map(red,Cc)),list(map(red,Bb))


def fastmat(pt,ev):
    rows=[]
    yy=ev(pt)
    for j in range(31):
        v=pt[:];v[j]+=p
        yy2=ev(v)
        rows.append([(coef(yy2,i)-coef(yy,i))//p %p for i in range(31)])
    return nmod_mat(rows,p)


def lam(m):
    a,r=m.nullspace()
    assert r==1
    return list(map(int,a.transpose().tolist()[0]))


def high(pt):
    C,M,_=data(pt+[0]*4)
    A=C[6]
    L=[0,0,A/2,0,1]
    k,j=pt[17:19]
    K=scale(-1,mul(C,mul(L,L)))
    F=scale(-2,mul(C,mul([0,1],L)))
    Y=add(mul(C,mul(M,M)),scale(k,K),scale(j,F))
    from tail_signs import src
    S=list(reversed(src.ssqrt(src.reverse_series(Y,32,17))[:17]))
    R=add(Y,scale(-1,mul(S,S)))
    return S[3:15]+[R[i] for i in [11,13,14,15]]


def checkrank():
    k,j,_=cross(tt,Q(2))
    pt=tt[:17]+[k,j]
    y=high(pt)
    rows=[]
    for i in range(19):
        pt1=pt[:];pt1[i]+=101
        rows.append([red((u-v)/101) for u,v in zip(high(pt1),y)])
    assert nmod_mat(rows,101).rank()==16


def jacauto(bt):
    # t[26] free; integer vector derivative
    c,m,u=data(bt)
    u=add(u,[bt[21]])
    s=[bt[25],bt[24],bt[23],0,bt[22]]
    h=add(mul(m,m),scale(-1,mul(u,u)),[bt[26]])
    rows=[]
    for j in range(31):
        bt1=bt[:];bt1[j]+=1
        c1,m1,u1=data(bt1)
        u1=add(u1,[bt1[21]])
        dc=add(c1,scale(-1,c))
        dm=add(m1,scale(-1,m))
        du=add(u1,scale(-1,u))
        ds=[bt1[25]-bt[25],bt1[24]-bt[24],bt1[23]-bt[23],0,bt1[22]-bt[22]]
        dr=[bt1[30]-bt[30],bt1[29]-bt[29],bt1[28]-bt[28],0,bt1[27]-bt[27]]
        dy=add(mul(dc,h),scale(2,mul(c,add(mul(m,dm),scale(-1,mul(u,du))))),scale(bt1[26]-bt[26],c),mul(ds,add(m,u)),mul(s,add(dm,du)),dr)
        rows.append([coef(dy,i) for i in range(31)])
    return fmpz_mat(rows)


def disc(tt,h,beta):
    k,j,_=cross(tt,h)
    mult=math.lcm(1,*[x.denominator for x in [tt[0]/2,j/k]])
    coeff=[]
    for i in range(63):
        q=mult*i
        pre=tt[:17]+[0,q,q*tt[0]/2,q*j/k,0,0,0,0,beta,0,0,0,0,0]
        assert all(x==int(x) for x in pre)
        mm=jacauto(list(map(int,pre)))
        def value(r):
            mc=fmpz_mat(mm)
            for g in range(7):mc[g,6-g]+=r
            return int(mc.det())
        d0,dp,dm=[value(j0) for j0 in (0,1,-1)]
        coeff.append([d0,(dp-dm)//2,(dp+dm)//2-d0])
    # evaluate Lagrange basis of 0..62 at sqrt(k)/mult via q^2=k
    m0,m1,m2=[[Q(0),Q(0)] for _ in range(3)]
    for i,vals in enumerate(coeff):
        r,s=Q(1),Q(0)
        for v in range(63):
            if v!=i:r,s=(-v*r+k*s/mult)/(i-v),(r/mult-v*s)/(i-v)
        for row,cc in zip((m0,m1,m2),vals):
            row[0]+=r*cc
            row[1]+=s*cc
    def prod(p,q):
        return p[0]*q[0]+k*p[1]*q[1],p[1]*q[0]+p[0]*q[1]
    D=[x-4*y for x,y in zip(prod(m1,m1),prod(m0,m2))]
    assert [sum(red(x)*45**j for j,x in enumerate(mm))%101 for mm in (m0,m1,m2)]==[52,100,39]
    assert D[0]>0 and D[0]**2>k*D[1]**2
    print("Real fold quadratic: positive discriminant at both square roots.")


def same_divisor():
    from b_simple_fold import derivative,pt
    mat0=derivative(pt)
    def det(r8):
        mm=fmpz_mat(mat0)
        for j in range(7):
            mm[j,6-j]+=r8-pt[25]
        return int(mm.det())
    b=(det(1)-det(-1))//2
    a=det(1)-b-det(0)
    dd=b*b-4*a*det(0)
    assert dd==694298763817916285985931938316315832852808621229433211123262980
    assert dd!=math.isqrt(dd)**2
    print("Earlier fold quadratic: nonsquare discriminant.")


def dot(ell,C,i=0):return sum(ell[j+i]*int(x) for j,x in enumerate(C))%101


def pivot(ell,I,free):
    slots=[0,1,2,3,4,5,6,8]
    piv=[j for j in slots if j not in free]
    m=nmod_mat([[ell[j+i] for j in piv] for i in I],101)
    det=int(m.det())
    if not det:return None
    vv=m.inv()*nmod_mat([[ell[j+i] for j in free] for i in I],101)
    def col(k):
        cc=[0]*9
        for i,j in enumerate(piv):cc[j]=-int(vv[i,k])*det%101
        cc[free[k]]=det
        return cc
    return [col(0),col(1)]


def calc(ell,I,free,Y,typ):
    vw=pivot(ell,I,free)
    if not vw:return [0,0,0]
    def f(z):
        A,B=z[6],z[5]
        d,l=(Y[30]*z[8]-A)*51,(Y[29]*z[8]-B)*51
        pre=(3*z[3]*z[8]-Y[27]*z[8]**2+4*A*l+4*B*d-4*A*B+2*d*l)%101
        zz=mul(z,z)
        return dot(ell,zz),pre,(2*z[3]*z[8]-A*B)%101 if typ==4 else dot(ell,zz,typ)
    aa,bb=vw
    quads=[(x,(w-x-y)%101,y) for x,y,w in zip(f(aa),f(bb),f(add(aa,bb)))]
    def rs(i,j):
        a,b,c=quads[i];d,e,f=quads[j]
        return ((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e))%101
    return [rs(0,1),rs(0,2),rs(1,2)]


def prepencil(lb,lc,Y,typ):
    aux=[(0,8),(1,8)]
    for i in ([5,6] if typ==4 else [4+typ]):
        I=[0,1,2,3,4,i]
        for fr in aux:
            samples=[]
            for s in range(101):
                ell=[(i*s+j)%101 for i,j in zip(lb,lc)]
                dd=calc(ell,I,fr,Y,typ)
                if any(dd):samples.append((s,dd))
                if len(samples)==53:break
            assert len(samples)==53
            ff=[poly(interpolate([(s,dd[j]) for s,dd in samples]),101) for j in range(3)]
            yield ff


def pencil(lb,lc,Y,typ):
    g=poly([],101)
    for ff in prepencil(lb,lc,Y,typ):
        for z in ff:g=g.gcd(z)
        assert [z.degree() for z in ff]==([50,50,48] if typ==4 else [50,52,50])
    assert g==poly([0,1] if typ==1 else [1],101)
    print("C type",typ,"homogeneous necessary-resultant gcd",g)


def extra_sheets(bt):
    from tail_signs import output
    # At the common target q8=0 and S=1. Use exactly opposite low readouts.
    b=bt[:]
    assert b[17]==b[21]==b[22]==b[23]==b[24]==b[30]==0 and b[25]==1
    assert b[18] and b[27:30]==[-b[i]%101 for i in (18,19,20)]
    b[27:30]=[-b[i] for i in (18,19,20)]
    other=b[:]
    for i in (18,19,20):
        other[i]=-b[i]
        other[i+9]=b[i]
    ct=b[:21]+[0,0,0,0,b[26],1,0,0,0,0]
    assert b_output(other)==b_output(b)==output(ct,-1)
    assert int(fastmat(other,b_output).det())==46
    assert int(fastmat(ct,lambda u:output(u,-1)).det())==25
    assert int(fastmat(other[:21]+ct[21:],lambda u:output(u,-1)).det())==25
    print("Additional regular real B and ordered C solutions: 46, 25, 25.")


def common():
    h=Q(2)
    k,j,minor=cross(tt,h)
    assert (k,j,minor)==(Q(219145,96),Q(1563233,96),192)
    assert math.isqrt(k.numerator*k.denominator)**2!=k.numerator*k.denominator
    checkrank()
    disc(tt,h,1)
    assert red(k)==45**2%101
    cc,bt=makepair(tt,h,1,45)
    bt[26]=45
    cc[25]=(cc[25]+45)%101
    assert (39*45**2+100*45+52)%101==0 and (78*45+100)%101
    extra_sheets(bt)
    Y=b_output(bt)
    assert all((a-b)%101==0 for a,b in zip(Y,boundary(cc,1)))
    mb=fastmat(bt,b_output)
    assert nmod_mat(jacauto(bt).tolist(),101)==mb
    mc=fastmat(cc,lambda t:boundary(t,1))
    assert int(mc.det())==8
    lb=lam(mb)
    lc=lam(nmod_mat(mc.tolist()[:20]+mc.tolist()[21:],101))
    assert [lb[3],lc[3]]==[40,97]
    assert [(lb[i]*lc[3]-lb[3]*lc[i])%101 for i in [5,6]]==[95,88]
    us=lam(mb.transpose())
    pts=[]
    for t in range(6):
        yy=b_output([x+t*v for x,v in zip(bt,us)])
        pts.append((t,sum(i*j for i,j in zip(lb,yy))%101))
    assert interpolate(pts)==[35,0,19,31,39,74]
    assert candidate(lc,1)==(0,57)
    c,m,_=data(cc)
    assert src.divide(m,c)[1][6]%101==7
    print("A high rank 16, regular C chart, simple B fold, both conormal minors.")
    for typ in (1,2,4):
        pencil(lb,lc,Y,typ)


if __name__=="__main__":
    same_divisor()
    common()
