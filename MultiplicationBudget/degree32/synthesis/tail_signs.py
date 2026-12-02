"""Regular real and conjugate C solutions over the same real open set."""
from bc_common import add, coef, mul, scale, src


def shaped(head, degrees, values):
    return add(src.mono(head), *(src.mono(j,a) for j,a in zip(degrees,values)))


def data(t):
    c = shaped(8, (6,5,4,3,2,1,0), t[:7])
    m = shaped(12, (10,9,8,6,5,4,3,2,1,0), t[7:17])
    m[7] = c[3]+c[6]*m[9]+c[5]*m[10]-2*c[6]*c[5]
    q,b,k,l = t[17:21]
    return c,m,add(scale(q,c),[0,l,k,0,b])


def output(t, sign):
    c,m,u = data(t)
    v8,v4,v2,v1,v0 = t[21:26]
    v = add(scale(v8,c),[v0,v1,v2,0,v4])
    beta,r4,r2,r1,r0 = t[26:]
    return add(mul(c,add(mul(m,m),scale(sign,mul(u,u)),v)),
               scale(beta,m),[r0,r1,r2,0,r4])


def b_output(t):
    c,m,u = data(t)
    u = add(u,[t[21]])
    s4,s2,s1,s0 = t[22:26]
    beta,r4,r2,r1,r0 = t[26:]
    return add(mul(c,add(mul(m,m),scale(-1,mul(u,u)))),
               mul([s0,s1,s2,0,s4],add(m,u)),scale(beta,c),[r0,r1,r2,0,r4])


def det_at(t,evaluate):
    # Centered, monic coefficient space has coordinates 0 through 30.
    p = 101
    y = evaluate(t)
    rows = []
    for j in range(31):
        x = t[:]
        x[j] += p
        yy = evaluate(x)
        diff = [coef(yy,i)-coef(y,i) for i in range(31)]
        assert all(a%p==0 for a in diff)
        rows.append([a//p%p for a in diff])
    return src.det_mod(rows,p)[0]


def boundary(t,j):
    c,m,_ = data(t)
    v8,v4,v2,v1,v0 = t[21:26]
    v = add(scale(v8,c), [v0,v1,v2,0,v4])
    beta,r4,r2,r1,r0 = t[26:]
    w = add(scale(t[17],c),src.mono(4,t[18]),src.mono(3-j,t[19]))
    z = t[20]
    return add(mul(c,add(mul(m,m),scale(-2,mul(src.mono(j),w)),
                         scale(-z,mul(w,w)),v)),scale(beta,m),[r0,r1,r2,0,r4])


def main():
    t = [2,-2,3,10,1,-2,1, 1,3,2,-3,2,1,2,4,-3,2,
         0,3,-5,-15, 4,3,-1,5,2, 5,7,6,-2,1]
    w = t[:]
    w[17:21] = [0,4,10,5]
    c,m,u = data(t)
    _,_,v = data(w)
    # U²+V² = 25*C + E.
    e = add(mul(u,u),mul(v,v),scale(-25,c))
    assert e==[-25,50,225,0,50]
    w[21] -= 25
    for i,j in enumerate((4,2,1,0)):
        w[22+i] -= coef(e,j)
    assert output(t,-1)==output(w,1)
    assert 2*c[3]-c[5]*c[6] == 24
    k,l = m[10]-c[6],m[9]-c[5]
    h = c[3]-c[6]*l-c[5]*k+2*k*l
    assert h==-12
    real_c = lambda x: output(x,-1)
    imaginary_c = lambda x: output(x,1)
    dets = [det_at(t,real_c),det_at(w,imaginary_c)]
    assert dets==[88,91]
    print("identical C target in real/imaginary parameterizations; determinants mod 101:", dets)
    # Move the C readout into the common B/C intersection, keeping both
    # C lifts. Each ordered B orientation now gives a real regular inverse.
    t[21:26] = [0,0,0,0,6]
    w[21:26] = [-25,-50,-225,-50,31]
    y = real_c(t)
    assert y==imaginary_c(w)
    bp = t[:21]+[0,0,0,0,5,6,7-15,6+25,-2+75,1]
    bm = t[:17]+[-v for v in t[17:21]]+[0,0,0,0,5,6,7+15,6-25,-2-75,1]
    assert b_output(bp)==b_output(bm)==y
    four = [det_at(bp,b_output),det_at(bm,b_output),det_at(t,real_c),det_at(w,imaginary_c)]
    assert four==[76,33,45,40]
    print("common regular B+, B-, C real and C conjugate target; determinants:",four)
    wall = t[:17]+[2,3,-5,0,4,3,-1,5,2,5,7,6,-2,1]
    determinants = [det_at(wall,lambda x:boundary(x,1)),
                    det_at(wall,lambda x:boundary(x,2))]
    assert determinants==[81,47]
    print("C signed boundary charts x, x², transverse determinants:", determinants)
    # Pole along x²: the residual limit 2*x²*C has degree 10 modulo W8;
    # the analogue 2*x²*M has degree 14 modulo W12.
    for head, p in [(8,c),(12,m)]:
        s = add(scale(13,src.mono(2)),p)
        check = add(mul(s,s),scale(-169,src.mono(4)),scale(-1,mul(p,p)))
        assert check==scale(26,mul(src.mono(2),p))
        assert len(check)-1==head+2


if __name__=="__main__":
    main()
