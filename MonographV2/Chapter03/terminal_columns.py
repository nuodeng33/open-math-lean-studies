"""Independently derive the two degree-14 and degree-15 pure columns.

The Lean file proves the shape and nonvanishing results. This script
checks that its seventeen input monomials are the literal terms of the two
jointly centered divisions, before applying the terminal weight analysis.
"""
import ast
from fractions import Fraction
from hashlib import sha256
import importlib.util
from pathlib import Path
import re
import sys

PIN = "7c5334415843ace4d5a87ed49846ef64df909290fad92c902b3c534cd1385f4c"

def require(test, label):
    if not test:
        raise ValueError(label)

def load(path):
    require(sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == PIN, "division script")
    spec = importlib.util.spec_from_file_location("division_source", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def mul(p, q):
    result = {}
    for i,a in p.items():
        for j,b in q.items():
            require(all(((i>>k)&63)+((j>>k)&63)<64 for k in range(0,246,6)), "overflow")
            result[i+j] = result.get(i+j,0)+a*b
    return {m:c for m,c in result.items() if c}

def expression(expr, slots):
    def visit(p):
        if isinstance(p, ast.Constant) and type(p.value) is int:
            return {0:Fraction(p.value)}
        if isinstance(p, ast.Name) and p.id in slots:
            return {1<<(6*slots[p.id]):Fraction(1)}
        if isinstance(p, ast.BinOp):
            a = visit(p.left)
            if isinstance(p.op, ast.Pow) and isinstance(p.right, ast.Constant) and p.right.value in (2,3):
                return mul(a,a) if p.right.value==2 else mul(mul(a,a),a)
            b = visit(p.right)
            if isinstance(p.op, ast.Mult):
                return mul(a,b)
            if isinstance(p.op, ast.Div) and set(b)=={0} and b[0]:
                return {m:c/b[0] for m,c in a.items()}
            if isinstance(p.op, (ast.Add,ast.Sub)):
                for m,c in b.items():
                    a[m] = a.get(m,0) + (c if isinstance(p.op,ast.Add) else -c)
                return {m:c for m,c in a.items() if c}
        raise ValueError("unsupported expression")
    return visit(ast.parse(expr,mode="eval").body)

def verify(text, rows, generator):
    for slot,high,low in (("top",30,29),("mid",26,25),("next",22,21),("low",18,17)):
        line=f"def {slot}Slot (swap : Bool) : Fin 31 := if swap then {low} else {high}"
        require(text.splitlines().count(line)==1,slot)
    header="""def pure (y : Fin 31 → E) (s : Bool) (x d : E) :=
  let Y := y (topSlot s)
  let q := y (midSlot s)
  let k := y (nextSlot s)
  let m := y 28
  let i := y 24
"""
    require(text.count(header)==1,"terminal inputs")
    rhs=" ".join(text.split(header)[1].split("\n\n")[0].split())
    rhs=rhs.replace("y (lowSlot s)","yLow").replace("y 20","y20").replace("^","**")
    for j in (1,2):
        ids=(10,15,18,38) if j==1 else (11,14,19,37)
        slots=dict(zip(("Y","q","k","yLow"),ids))
        slots.update(x=4,d=24,m=13,i=17,y20=40)
        got=expression(rhs,slots)
        selected={}
        for key,c in rows[j].data.items():
            if any(generator.exponent(key,k) for k in (0,1,2,3,6,8,9)):
                continue
            if sum(generator.exponent(key,k) for k in generator.DIRECTION)==2-j:
                selected[key]=c
        require(len(selected)==17 and selected==got,f"pure column {j}")
    return 34

def main(source,derive):
    gen=load(derive)
    rows=gen.projected_rows()
    text=source.read_text(encoding="utf8")
    print("Pure coefficients matched",verify(text,rows,gen))
    for left,right in (("y (lowSlot s)","y 20"),("q*d^2","q*d^3"),
                       ("- q*d^2","+ q*d^2"),("then 17 else 18","then 18 else 17")):
        try:
            verify(text.replace(left,right),rows,gen)
        except ValueError:
            continue
        raise ValueError("invalid row was accepted")
    print("All four altered inputs rejected.")

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    if len(sys.argv)==3:
        main(Path(sys.argv[1]),Path(sys.argv[2]))
    else:
        main(root/"Lean/SecondOriginalTerminalLabels.lean",root.parent/"Shift/derive_rows.py")
