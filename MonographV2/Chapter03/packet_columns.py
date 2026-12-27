"""Independent rational derivation of the two initial systems of Section 3.6.
The input to this verifier is a Lean file of rational sparse polynomials.
No stored elimination data or computer algebra package is used.
"""
from fractions import Fraction
from hashlib import sha256
import importlib.util
from pathlib import Path
import re
import sys

PIN = "7c5334415843ace4d5a87ed49846ef64df909290fad92c902b3c534cd1385f4c"
EXTRA = tuple((32-j-(3 if j%2 else 0))//2 for j in range(21))
FIRST = (1,1,2,2,2,1,1,1,3,2,1,1,2,1,2,3,4,3,5,4,0)+EXTRA
DEEP = (4,4,2,2,2,4,4,4,3,2,1,1,2,7,2,3,4,3,5,4,0)+EXTRA
ORDERS = ((1,2,1,2,1,2,2,3,4,1,2),(4,8,4,8,4,2,2,3,4,4,2))


def require(test,label):
    if not test:
        raise ValueError(label)


def load(path):
    require(sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()==PIN,"monic division")
    spec = importlib.util.spec_from_file_location("packet_division", path)
    g = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    # Here no odd variable is set to square zero. Keep every power.
    g.ODD_MASK = 0
    g.HIGH = sum(32 << (6*j) for j in range(42))
    return g


def calculate(g,deep):
    var = g.variable
    exp = g.exponent
    add,product,times,divide = g.add,g.product,g.times,g.divide
    Z,O = g.ZERO,g.ONE

    def const(c):
        return g.Jet({0: Fraction(c)})

    def over_o(p):
        require(all(exp(k,4) for k in p.data),"division by o")
        return g.Jet({k-var(4):v for k,v in p.data.items()})

    def reverse(p):
        require(all(exp(k,5)<=3 for k in p.data),"degree in alpha")
        return g.Jet({k+(3-2*exp(k,5))*var(5):v for k,v in p.data.items()})

    def offset(p,q):
        return add(p,times(q,-1))

    def equal(a,b):
        require(a.data==b.data,"inconsistent section or slope")

    values = [g.Jet({var(j): Fraction(1)}) for j in range(42)]
    a,b,d,s,o,e,t,p,c,r,y,n,m,w,v,z,i,j,k,l,u,*labels = values
    if deep:
        a = a+3*y/8
        t = t+y/16
    Y = [Z]*32+[O]
    Y[29],Y[30],Y[27],Y[28] = w*o,y,w*o*n,m
    Y[25],Y[26],Y[24],Y[23],Y[22],Y[21] = w*o*v,z,i,w*o*j,k,w*o*l
    for idx,label in enumerate(labels):
        Y[idx] = label*(o*w if idx%2 else O)
    T,V,W = g.section(Y,a,b*o,d,O,o,Z)
    T[3] = T[3]-o*p/2
    P = divide(offset(Y,product(product(T,T),V)),T)[0]
    L = divide(T,V)[1]
    A,B,k,l = V[6],V[5],W[2],W[1]
    h = V[3]-A*l-B*k+2*k*l
    equal(P[11],o*p)
    equal(P[10],Z)
    equal(P[9],A*o*p)
    N = over_o(V[4]*P[11]-P[7])
    J = over_o(L[3]-k*o-l)
    D = add(T,times(W,t),[c+const(Fraction(2,27)),r*o,s])
    Q,R = divide(Y,D)
    r11,r10,r9,r7,r6,r5,r3 = [
        over_o(R[j]-R[8]*(V+[Z]*3)[j]) if j%2 else (R[j]-R[8]*(V+[Z]*3)[j])
        for j in (11,10,9,7,6,5,3)]
    r9 = r9-A*r11
    r7 = r7-A*r9-over_o(B)*r10-V[4]*r11
    U = [Z,B-l,A-k,Z,O]
    # At this stage slot 5 represents alpha. Reverse it only after
    # recovering and cancelling the free constant u from the three rows.
    C = offset(V,add(times(U,e),[u]))
    S = divide(Q,C)[1]
    equal(S[6].partial(20),O)
    equal(S[5].partial(20),o)
    equal(S[3].partial(20),L[3]-o*p+2*(o*p-e*h))
    S = [g.Jet({k:c for k,c in q.data.items() if exp(k,20)==0}) for q in S]
    q5 = reverse(over_o(S[5])-S[6])
    q3 = reverse(over_o(S[3]-k*S[5]-l*S[6])-(J-p)*S[6])
    rows = (J-e*N,over_o(h)-e*p,q5,q3,r11,r10,r9,r7,r6,r5,r3)
    out = []
    weights = (FIRST,DEEP)[deep]
    for j,row in enumerate(rows):
        target = ORDERS[deep][j]
        part = {}
        for key,val in row.data.items():
            require(not exp(key,4)%2 and not exp(key,20),"unpaired o or free u")
            weight = sum(c*exp(key,m) for m,c in enumerate(weights))
            require(weight>=target,"lower order term")
            if weight==target:
                m = key-(exp(key,4)//2)*var(4)
                require(m not in part,"duplicate")
                part[m] = val
        require(part,"empty initial form")
        out.append(part)
    return sum(len(r.data) for r in rows),out


def verify(text,expected):
    rows = re.findall(r"(?m)^def row([0-9]+) : RP := \[(.*)\]$",text)
    require([int(i) for i,_ in rows]==list(range(11)),"row numbers")
    for (_,body),p in zip(rows,expected):
        got = []
        for term in body.split(", "):
            match = re.fullmatch(r"\(([0-9]+),(-?[0-9]+(?:/[0-9]+)?)\)",term)
            require(match,"monomial format")
            got.append((int(match[1]),Fraction(match[2])))
        require(got==sorted(p.items()),"wrong coefficients")


def main(kind,source,derive):
    require(kind in ("First","Deep"),"unknown chart")
    g = load(derive)
    size,expected = calculate(g,int(kind=="Deep"))
    text = source.read_text(encoding="utf8")
    verify(text,expected)
    print(kind,"raw terms",size,"initial terms",sum(map(len,expected)))
    changed = re.sub(r"(def row0 : RP := \[\([0-9]+,)(-?[0-9]+(?:/[0-9]+)?)",r"\g<1>0",text,count=1)
    switched = text.replace("def row8 :","def row7 :")
    for bad in (changed,switched):
        try:
            verify(bad,expected)
        except ValueError:
            continue
        raise ValueError("altered packet data accepted")
    print("Two altered inputs rejected.")


if __name__=="__main__":
    if len(sys.argv)==4:
        main(sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3]))
    else:
        here = Path(__file__).resolve().parent
        for kind in ("First","Deep"):
            main(kind,here/"Lean"/("SixthPacket"+kind+"Data.lean"),here.parent/"Shift/derive_rows.py")
