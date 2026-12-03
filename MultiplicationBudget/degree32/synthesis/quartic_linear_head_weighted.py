"""Weighted null jet for the pure quadratic Newton shape, before specializing the angular coefficients."""
from flint import fmpq_mpoly_ctx


def rows(split_high=False):
    names=('e','p','r','b','l','j','z','B','A','K6','K3','D7','chi')
    names+=tuple('Y'+str(i) for i in range(3,31))
    C=fmpq_mpoly_ctx.get(names)
    e,p,r,b,l,j,z,B,A,K6,K3,D7,chi,*y=C.gens()
    Z,O=C.constant(0),C.constant(1)
    Y=dict(zip(range(3,31),y));Y[29]=3*B;Y[10]=Z;Y[32]=O
    B0=B-2*l/3
    d={10:e**2*(Y[30]-A)/2,9:e**3*(B0+l),8:p,7:e**5*D7,
       6:e**2*p*K6,5:e**3*(p*B0+z),4:r,3:e**5*p*K3,2:O,1:e**3*(l*r+j),0:b}
    if split_high:
        # Interpret the two free parameters as the integral differences
        # D6-A D8 and D3-chi D8 even when D8 is small.
        d[6]=e**2*(p*A+e**4*K6)
        d[3]=e**5*(p*chi+e**4*K3)
    yy=[Y.get(i,Z)*e**(32-i) for i in range(33)]
    for i in range(32,11,-1):
        for m,v in d.items():
            yy[i-12+m]-=yy[i]*v
    for n,head,k in ((6,A,2),(5,B0,3),(3,chi,5)):yy[n]-=yy[8]*head*e**k
    ans=[]
    for n in (3,5,7,9,11,6):
        f=yy[n] if n==6 else yy[n]/e**3
        data={}
        for m,v in f.to_dict().items():
            assert m[0]%2==0
            data[(m[0]//2,)+m[1:]]=v
        ans.append(C.from_dict(data))
    return C,ans


def main():
    C,fs=rows();t,p,r,b,l,j,z,B,*_=C.gens()
    weights=(3,1,2,3,5,2,6)
    ds=(4,6,3,5,2,4)
    lead=[]
    for f,n in zip(fs,ds):
        assert all(sum(m[k]*v for k,v in enumerate(weights))>=n for m in f.to_dict())
        lead.append(C.from_dict({m:v for m,v in f.to_dict().items() if sum(m[k]*w for k,w in enumerate(weights))==n}))
    columns=(5,3,4,6)
    for k,idx,guard in zip(range(4),(4,2,3,1),(2,2*B,-1,-3)):
        f=lead[idx]
        assert f.derivative(columns[k])==guard
        assert all(not f.derivative(c) for c in columns[k+1:])
    transverse={0:0}
    J=3*B*p*p/2
    beta=3*p*r+p**3/2
    def insert(f):
        return f.subs(transverse).compose(t,p,r,beta,l,J,z,*C.gens()[7:])
    assert not insert(lead[4]) and not insert(lead[2])
    assert insert(lead[5])==-3*(r+p*p)**2
    assert insert(lead[0])==5*B*p*p*(p*p-3*r)
    split,split_rows=rows(split_high=True)
    assert all(sum(m[k]*w for k,w in enumerate(weights))>=d and (sum(m[k]*w for k,w in enumerate(weights))-d)%5==0
               for f,d in zip(split_rows,ds) for m in f.to_dict())
    print('Full odd/even remainder supports have weights at least 4,6,3,5,2,4.')
    print('The exceptional high-five difference must be O(delta^6); when t=o(delta^3) the quadratic initial cone is empty.')


if __name__=='__main__':main()
