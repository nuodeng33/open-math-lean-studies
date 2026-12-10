from importlib import import_module
W=import_module('verify-reflection-pencil-witness')
p=W.p; m=lambda i,a:{i:(a%p,0,0,0)}
add,mul=W.plus,W.times
scale=lambda x,a:W.scale(x,(a%p,0,0,0))
e={s:(i+1)**2%p if s in W.even else 0 for i,s in enumerate(W.labels)}
A,K=e['H6'],e['T10']
H=add(m(4,1),m(3,A))
T=add(m(6,1),m(5,K),m(3,e['T6']))
C0=add(H,m(2,e['E4']),m(1,e['E2']))
D1=add(T,scale(H,e['W0']),m(2,e['W4']),m(1,e['W2']))
D2=add(T,scale(H,e['B8']),m(2,e['B4']),m(1,e['B2']))
r,c,s=e['R20'],e['V0'],e['R12']
S_E=mul(D1,add(D2,m(0,r)))
S_W=mul(C0,add(D2,m(0,r)))
S_B=add(mul(C0,D1),scale(T,c),scale(H,e['V8']),m(1,e['V2']),m(2,e['V4']))
S_V=D2
def column(label):
    a,b,c9,c5,c3=(int(label==k) for k in ('H5','H3','T9','T5','T3'))
    h=add(m(2,a),m(1,b))
    t=add(m(4,c9),m(3,b+A*c9+(K-2*A)*a),m(2,c5),m(1,c3))
    Y=add(mul(add(h,m(0,int(label=='E1'))),S_E),
          mul(add(scale(h,e['W0']),t,m(0,int(label=='W1'))),S_W),
          mul(add(scale(h,e['B8']),t,m(0,int(label=='B1'))),S_B),
          mul(add(scale(h,e['V8']),scale(t,c),m(0,int(label=='V1'))),S_V),
          scale(h,e['R8']),scale(t,s),m(0,int(label=='R1')))
    return [Y.get(i,W.Z)[0] for i in range(15)]
MT=list(map(list,zip(*(column(s) for s in W.odd))))
assert MT==[r[21:] for r in W.M[16:]]
rp=[14,13,12,11,10,6,0]
cp=[W.odd.index(s) for s in ['H5','H3','E1','T3','B1','V1','R1']]
K0=[[MT[i][j] for j in cp] for i in rp]
assert all(K0[i][j]==0 for i in range(7) for j in range(i+1,7))
assert [K0[i][i] for i in range(7)]==[1,3,1,2,1,1,1]
assert W.rref(K0)==(7,6)
print('PASS product-rule odd matrix and uniform seven-pivot triangular structure')
delta=add(S_W,scale(S_B,-1))
assert not any(k>8 for k in delta)
assert delta.get(8,W.Z)[0]==(e['B8']-e['W0'])%p
print('PASS W1 residual has degree at most 8 and z^8 coefficient B8-W0')
# T5 direction with T9=W1=0, after high eliminations through Z^10.
t2=add(m(2,1),m(1,K-A))
S_t=add(S_W,S_B,scale(S_V,c),m(0,s))
tcol=add(scale(S_E,-2),mul(t2,S_t))
tcol=add(tcol,scale(S_B,-tcol.get(10,W.Z)[0]))
t6=e['T6'];e4=e['E4'];e2=e['E2']
ell=-2*(-A**3+A*A*K+2*A*e4-e2-e4*K+t6)
assert tcol.get(9,W.Z)[0]==ell%p
print('PASS T5 independent Z^9 pivot formula')
