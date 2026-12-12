"""Over ZZ, check the joint A chart identity and the change from the seven rows.
No solver or modular decisions enter the verification.
"""
from hashlib import sha256
import lzma
from pathlib import Path

from a_shift_high import ctx, K, u, w, l, g, b, R, one, zero, ee, twin


def amplitude(m):
    return sum(m[:5])+m[4]+sum(m[22:])


def lowest(pp,degree):
    assert min(map(amplitude,pp.monoms()))==degree
    return ctx.from_dict({m:c for m,c in pp.to_dict().items()
                          if amplitude(m)==degree and not sum(m[7:34])})


heads=[lowest(pp,d) for pp,d in zip(ee+[twin],[2,3,3,3,5,5,5,5])]
# g, j, U, W, Y, L are the variables in the identity. Inside the larger
# coefficient ring use the slots g, K, u, w, b^2, l respectively.
j=K


def conv(P,i):
    return sum((P[ii]*P[i-ii] for ii in range(max(0,i-12),min(12,i)+1)),zero)


def build():
    P=[zero]*13
    P[12],P[10],P[9],P[8],P[7],P[6],P[5],P[4],P[3]=one,-one,-b,l,2*b,u,b*w,g,b*j
    P[2]=-conv(P,14)/2
    P[1]=-conv(P,13)/2
    P[0]=-conv(P,12)/2
    assert all(not conv(P,i) for i in (12,13,14))
    def row(i):
        vv=conv(P,i)
        if i%2:
            assert not vv%b
            vv=vv//b
        assert all(m[5]%2==0 for m in vv.monoms())
        return vv
    s,t,h=u-b*b-1+2*l,w+1+2*l,j+b*b+2-6*l
    r=row(8)
    H6,H5,H3=row(6)+2*r,row(5)+2*r,row(3)-6*r
    A,B,C,D=[row(i) for i in (11,10,9,7)]
    F=[A,B,C,D,2*t*H6-r*(h+3*s+3*t),s*H5-t*H6,s*H3-h*H6,t*H3-h*H5]
    # Compare by an invertible triangular row operation, including the
    # complementary row. Solve for the free degree-fifteen target from E0.
    args=list(ctx.gens())
    args[:7]=[one,s,b*t,one-l,g,b,one]
    args[34]=-conv(P,15)
    old=[pp.compose(*args) for pp in heads]
    expected=[b*A,B,b*C,b*D-2*b*B-2*b*C,
              b*F[4],2*b*F[5],2*b*F[6],2*b*b*F[7]]
    assert old==expected
    return F


def integer_rows():
    result=[]
    for ff in build():
        row={}
        for m,c in (4*ff).to_dict().items():
            assert c.q==1 and not any(m[6:]) and m[5]%2==0
            row[(m[4],m[0],m[1],m[2],m[5]//2,m[3])]=int(c)
        result.append(row)
    return result


def check():
    polys=integer_rows()
    raw=Path(__file__).with_name("a_joint_certificate.xz").read_bytes()
    assert sha256(raw).hexdigest()=="2fa33954d27f071e6a85396495d0eaa28331a9617b95b0246146dc467e117de8"
    lines=lzma.decompress(raw).splitlines()
    D=int(lines[0])
    assert D>0 and D.bit_length()==2129 and len(lines)==3110
    lhs={}
    used=set()
    for line in lines[1:]:
        i,*mm,c=map(int,line.split())
        assert 0<=i<8 and len(mm)==6 and min(mm)>=0 and c
        key=i,*mm
        assert key not in used
        used.add(key)
        for m,v in polys[i].items():
            idx=tuple(a+b0 for a,b0 in zip(m,mm))
            assert sum(idx)<=10
            lhs[idx]=lhs.get(idx,0)+c*v
    assert {k:v for k,v in lhs.items() if v}=={(0,0,0,0,4,0):D}
    print("All eight amplitude equations matched. Integer identity: 3109 terms, D*Y^4, D has 2129 bits.")


if __name__=="__main__":
    check()
