"""Check the projective input rows against six pinned ReviewB systems.
The Lean proof works homogeneously, so this check needs no choice of a
root or dehomogenizing variable in an extension of the residue field.
"""
from hashlib import sha256
from pathlib import Path
import json
import lzma
import re
import sys

PIN = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"


def check(test,label):
    if not test:
        raise ValueError(label)


def read(path):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest()==PIN,"ReviewB archive")
    return json.loads(lzma.decompress(raw))


def terms(text,variables,weights=None,values=None):
    result = {}
    degree = None
    for word in text.replace(" ","").split("+"):
        coeff = 1
        exps = dict.fromkeys(variables,0)
        for letter in word.split("*"):
            if letter.isdigit():
                coeff *= int(letter)
            else:
                var,_,power = letter.partition("^")
                check(var in variables and (not power or power.isdigit()),"variable")
                exps[var] += int(power or 1)
        if weights is not None:
            value = sum(weights[v]*n for v,n in exps.items())
            if degree is None:
                degree = value
            check(degree==value,"inhomogeneous row")
        for var,c in (values or {}).items():
            coeff *= c**exps.pop(var)
        key = tuple(sorted((v,n)for v,n in exps.items() if n))
        result[key] = (result.get(key,0)+coeff)%31
    return {k:c for k,c in result.items() if c}


def projective(text,archive):
    total = 0
    for start,name,order,weights,pivots in (
        (211,"r1","adtcsw",(3,1,2,3,1,1),"acdst"),
        (216,"s1","dtcwr",(1,2,3,4,2),"d")):
        theorem = "shared_axis" if name=="r1" else "s_axis"
        src = text.split("theorem "+theorem+" ",1)[-1].split(":= by",1)[0]
        rows = re.findall(r"\(_?h([0-9]+) : ([^=\n]+)=0\)",src)
        check([int(i) for i,p in rows]==list(range(7 if start==211 else 6)),"row numbering")
        for idx,piv in enumerate(pivots,start):
            group,key,data = archive[idx][:3]
            check(group=="reflection_tenth_complete" and key==name+piv,"chart name")
            slots,p,raw = data.split("\n",2)
            values = {k:0 for k in order[:order.index(piv)]}
            values[piv] = 1
            check(set(slots.split(","))==set(order)-set(values) and p=="31","coordinates")
            actual = [terms(s,order,dict(zip(order,weights)),values)for _,s in rows]
            expected = [terms(s.strip(),slots.split(","))for s in raw.split(",") if s.strip()]
            check([row for row in actual if row]==expected,"projective system "+key)
            total += len(expected)
    return total


def main(file,source):
    archive = read(file)
    text = source.read_text(encoding="utf8")
    print("Matched six dehomogenizations,",projective(text,archive),"nonzero rows.")
    for a,b in (("2*s + 30*w","2*s + 29*w"),("11*d^2 + 11*t","11*d^3 + 11*t"),
                ("26*d^4 + d^2*t","26*d^4 + d^2*c"),("h5 : 19*d^3","h5 : 20*d^3")):
        try:
            projective(text.replace(a,b),archive)
        except ValueError:
            continue
        raise ValueError("altered row accepted")
    print("Four altered inputs rejected.")


if __name__=="__main__":
    root = Path(__file__).resolve().parent
    if len(sys.argv)==3:
        main(Path(sys.argv[1]),Path(sys.argv[2]))
    else:
        main(root.parent.parent/"Monograph/ABC/ReviewB/bases.json.xz",
             root/"Lean/FirstResidueAxes.lean")
