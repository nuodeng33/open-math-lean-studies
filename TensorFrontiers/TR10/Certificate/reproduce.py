"""Recreate and compare every generated Lean source from the integer arrays.

Run beside frame.json and vertices.json, using Python 3.11 or newer.
No generated file is written. Lean rechecks the arrays without importing
Python results or assuming that this script is correct.
"""

import hashlib
import itertools
import json
from collections import defaultdict
from itertools import accumulate, combinations
from pathlib import Path

from coordinates import pivots
from dual_tables import derive

data = Path(__file__).resolve().parent
where = data.parents[1] / "Lean" / "TensorFrontiers" / "TR10" / "Cubic" / "Instance"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
checked = set()
prefix = "TensorFrontiers.TR10.Cubic."
ns = prefix + "Instance"


def header(deps, doc):
    return (
        "module\n\n"
        + "".join("public import " + prefix + d + "\n" for d in deps)
        + "\n/-! "
        + doc
        + " -/\n\n@[expose] public section\nset_option autoImplicit false\nnamespace "
        + ns
        + "\n\n"
    )


def write(n, s):
    s = s.rstrip() + "\n\nend " + ns + "\n"
    p = where / (n + ".lean")
    if p.read_text(encoding="utf-8") != s:
        raise ValueError("Inconsistent Lean input " + str(p))
    checked.add(p.stem)
    print("MATCH", n, len(s.encode("utf-8")))


def words(values, w):
    assert all(0 <= v < 1 << w for v in values)
    return sum(v << (w * i) for i, v in enumerate(values))


def lookup(name, values, w=None, bits=12288):
    w = w or max(1, max(values).bit_length())
    chunk = 1 << ((max(1, bits // w)).bit_length() - 1)
    V = [hex(words(values[i : i + chunk], w)) for i in range(0, len(values), chunk)]

    def node(l, h, k):
        if h == l + 1:
            return V[l]
        c = (l + h) // 2
        tab = "\n" + " " * k
        return (
            "(bif Nat.blt i "
            + str(c * chunk)
            + " then"
            + tab
            + "  "
            + node(l, c, k + 2)
            + tab
            + "else"
            + tab
            + "  "
            + node(c, h, k + 2)
            + ")"
        )

    sub = f"((i &&& {chunk - 1}) * {w})"
    return f"def {name} (i : ℕ) : ℕ :=\n  ({node(0, len(V), 2)} >>> {sub}) &&& {2**w - 1}\n\n"


original = (data / "frame.json").read_bytes()
assert (
    hashlib.sha256(original).hexdigest()
    == "ac638d7808b047b3cb95f4bf0025d992e8f2debbc1896a7bb8690e75ace71e0c"
)
frame = json.loads(original)
F = frame["faces"]
n, m = len(frame["near"]), len(F)


def faces():
    s = header(["Verify.Loop"], "Oriented tetrahedra in strictly increasing order of vertex masks.")
    s += lookup("vertices", [words(t, 11) for t in F], 44)
    s += """
def face (u : Fin 9215) (k : Fin 4) : Fin 1428 :=
  ⟨((vertices u.val >>> (k.val * 11)) &&& 2047) % 1428, Nat.mod_lt _ (by decide)⟩
"""
    write("Faces", s)


def hashing(pairs, slots=16384, rows=4093):
    buckets = defaultdict(list)
    for i, j in pairs:
        k = i * n + j
        buckets[k % rows].append(k)
    shifts = [0] * rows
    used = {}
    for group, V in sorted(buckets.items(), key=lambda t: (-len(t[1]), t[0])):
        assert len({v % slots for v in V}) == len(V)
        for a in range(slots):
            if all((v + a) % slots not in used for v in V):
                shifts[group] = a
                for v in V:
                    used[(v + a) % slots] = divmod(v, n)
                break
        else:
            raise ValueError(group)
    print("hash check", max(shifts), len(used))
    assert len(used) == len(pairs)
    return shifts, used


def cochains():
    pairs = {tuple(sorted(e)) for t in F for e in combinations(t, 2)}
    shifts, used = hashing(pairs)
    B = {(i, j): words([v + 8 for v in vals[:7]], 4) for i, j, *vals in frame["edges"]}
    s = header(
        ["Instance.Faces"], "Edge displacements, signed cochain words, and the four collars."
    )
    s += lookup("move", shifts)
    s += lookup("edgeVal", [B.get(used.get(k), 0x8888888) for k in range(16384)], 28)
    s += lookup("tagVal", [4 if i is None else i for i in frame["near"]])
    s += """
def edgeWord (i j : Fin 1428) : ℕ :=
  let k := i.val * 1428 + j.val
  edgeVal ((k + move (k % 4093)) &&& 16383)

def fInt (a : Fin 4) (i j : Fin 1428) : ℤ :=
  Int.ofNat ((edgeWord i j >>> (a.val * 4)) &&& 15) - 8

def bInt (a : Fin 4) (i j : Fin 1428) : ℤ :=
  Int.ofNat ((edgeWord i j >>> (16 + a.val * 4)) &&& 15) - 8

def near (i : Fin 1428) : Option (Fin 4) :=
  let a := tagVal i.val
  if h : a < 4 then some ⟨a,h⟩ else none
"""
    write("Values", s)


def check(s, name, size, test, values=None, chunk=96):
    s += "\n"

    def pop(lo, n):
        title = name + f"_{lo}_{n}"
        if values is None:
            target = f"block ({test}) {lo} {n} = true"
            join = "block_join"
        else:
            h = sum(values[lo : lo + n])
            target = f"subtotal ({test}) {lo} {n} = {h}"
            join = "subtotal_join"
        if n <= chunk:
            a = f"private theorem {title} : {target} := by decide +kernel\n"
        else:
            l = n // 2
            left, u = pop(lo, l)
            right, v = pop(lo + l, n - l)
            a = (
                left
                + right
                + f"private theorem {title} : {target} :=\n  {join} (lo := {lo}) (a := {l}) (b := {n - l}) {u} {v}\n"
            )
        return a, title

    proof, title = pop(0, size)
    if values is None:
        result = f"theorem {name} : ∀ u, ({test}) u = true := all_checked {title}\n"
    else:
        result = f"theorem {name} : (∑ u, ({test}) u) ≠ 0 :=\n  ne_of_eq_of_ne (total_checked {title}) (by decide)\n"
    return s + proof + "\n" + result


def prolog(deps, doc):
    return (
        header(deps, doc)
        + "open Verify\nset_option maxRecDepth 12000\nset_option maxHeartbeats 1200000\n\n"
    )


def cochain_checks():
    d = ["Instance.Values", "Upper.Check.Terms"]
    s = prolog(d, "Three oriented triangles per tetrahedron and all collar constraints.")
    write("Closed", check(s, "closed", m, "Upper.Check.valid face fInt bInt near"))
    s = prolog(d, "Signed periods on the five marked rings and the exterior trilinear pairing.")
    M = {(i, j): val[:4] for i, j, *val in frame["edges"]}

    def ed(a, i, j):
        return M.get((i, j), [0] * 4)[a] if i <= j else -ed(a, j, i)

    def cup(T):
        if min(T) < 12:
            return 0
        i, j, k, l = T

        def x(a):
            return ed(a, i, j), ed(a, j, k), ed(a, k, l)

        (a, b, c), (d, e, f), (g, h, i) = map(x, range(3))
        return a * e * i + b * f * g + c * d * h - c * e * g - a * f * h - b * d * i

    def period(x, u):
        i, j, k, l = u
        return (
            ed(x // 3, j, i)
            if k == 3 * (x // 3) + (x + 1) % 3 and l == 3 * (x // 3) + (x + 2) % 3
            else 0
        )

    V = [cup(t) for t in F]
    print("cup", sum(V))
    assert abs(sum(V)) == 6
    s = check(s, "cup", m, "Upper.Check.cupTerm face fInt", V, 160)
    for a in (0, 1, 2, 3, 6):
        V = [period(a, t) for t in F]
        print("period", a, sum(V))
        assert abs(sum(V)) == 1
        s = check(s, "seam" + str(a), m, "Upper.Check.periodTerm face fInt " + str(a), V, 320)
    write("Pairing", s)


D = derive(F, json.loads((data / "vertices.json").read_bytes()))


def pack_inc():
    rows = [[] for _ in range(n)]
    for t, T in enumerate(F):
        for i in T:
            rows[i].append(t)
    L = list(map(len, rows))
    print("vertex degrees", min(L), max(L))
    offs = list(accumulate(L, initial=0))
    s = header(["Instance.Faces"], "Increasing lists of incident tetrahedra indexed by vertex.")
    s += lookup("incEntry", [t for ts in rows for t in ts], 14)
    s += lookup("incFirst", offs)
    s += """
def sublist (j : ℕ) : ℕ → List (Fin 9215)
  | 0 => []
  | k+1 => ⟨incEntry j % 9215, Nat.mod_lt _ (by decide)⟩ :: sublist (j+1) k

def inc (i : Fin 1428) : List (Fin 9215) :=
  let j := incFirst i.val
  sublist j (incFirst (i.val + 1) - j)
"""
    write("Stars", s)
    s = prolog(
        ["Instance.Stars", "Verify.Incidence"],
        "Exactly four vertex incidences per tetrahedron in total.",
    )
    s = check(s, "scanned", n, "incidence face inc", chunk=24)
    s = check(s, "numInc", n, "sizeOfRow inc", L, 60)
    s = s.replace("∑ u, (sizeOfRow inc) u) ≠ 0", "∑ u, (sizeOfRow inc) u) = 36860").replace(
        "ne_of_eq_of_ne (total_checked numInc_0_1428) (by decide)", "total_checked numInc_0_1428"
    )
    write("Count", s)
    return rows


def pack_dual():
    E = D["edges"]
    P = D["panels"]
    slots = []
    for e in range(2 * m):
        for t in E[2 * e : 2 * e + 2]:
            a = P[4 * t : 4 * t + 4].index(e)
            slots.append(4 * t + a)
    s = header(["Instance.Faces"], "Each side records a tetrahedron and the omitted local vertex.")
    s += lookup("sideWord", [words(slots[i : i + 2], 16) for i in range(0, len(slots), 2)], 32)
    s += """
def side (i : Fin (2*9215)) (b : Bool) : Fin 9215 × Fin 4 :=
  let q := (sideWord i.val >>> (bif b then 16 else 0)) &&& 65535
  (⟨(q >>> 2) % 9215, Nat.mod_lt _ (by decide)⟩, ⟨q % 4, Nat.mod_lt _ (by decide)⟩)
"""
    write("Dual", s)
    s = prolog(
        ["Instance.Dual", "Verify.Balance"],
        "Coverage and opposite orientation of every triangular face.",
    )
    s = check(s, "sorted", m, "distinct face", chunk=192)
    s = check(s, "opposite", 2 * m, "paired face side", chunk=128)
    write("Orientation", s)


def pack_graph(rows):
    s = header(["Instance.Stars"], "Closed neighbor masks and untrusted lookups for four-cliques.")
    s += lookup(
        "bonds", [sum(1 << u for u in set().union(*(set(F[t]) for t in ts))) for ts in rows], n
    )
    keys = [sum(1 << i for i in t) for t in F]
    slots = 16411
    a = 4253
    groups = defaultdict(list)
    for i, k in enumerate(keys):
        groups[k % a].append((i, k))
    A = [0] * a
    B = [None] * slots
    for g, T in sorted(groups.items(), key=lambda p: -len(p[1])):
        assert len({k % slots for i, k in T}) == len(T)
        for d in range(slots):
            if all(B[(k + d) % slots] is None for i, k in T):
                A[g] = d
                for i, k in T:
                    B[(k + d) % slots] = i
                break
        else:
            raise ArithmeticError
    print("table shifts", max(A))
    s += lookup("faceShift", A)
    s += lookup("faceValue", [i or 0 for i in B])
    s += """
def adj (i : Fin 1428) : ℕ := bonds i.val
def search (k : ℕ) : Fin 9215 :=
  ⟨faceValue ((k + faceShift (k % 4253)) % 16411) % 9215, Nat.mod_lt _ (by decide)⟩
"""
    write("Adjacency", s)


def blocks(A, width):
    assert len(A) % width == 0
    return [A[i : i + width] for i in range(0, len(A), width)]


def face_tables():
    s = lookup("dualPanel", [words(x, 15) for x in blocks(D["panels"], 4)], 60)
    s += """
def ends (e : Fin 18430) : Fin 9215 × Fin 9215 :=
  ((side e false).1, (side e true).1)

def panel (u : Fin 9215) (i : Fin 4) : Fin 18430 :=
  ⟨((dualPanel u.val >>> (15 * i.val)) &&& 32767) % 18430, Nat.mod_lt _ (by decide)⟩

"""
    return s


def extra_tables():
    T = D
    s = lookup("dualParents", [x + (y << 14) for x, y in zip(T["parent"], T["depth"])], 20)
    s += lookup("dualSteps", [x + (y << 8) for x, y in zip(T["level"], T["why"])], 22)
    s += lookup("localRoot", T["starRoot"], 14)
    s += lookup(
        "localPath",
        [
            words(w, 19)
            for w in blocks([x + (y << 14) for x, y in zip(T["starParent"], T["starDepth"])], 4)
        ],
        76,
    )
    s += lookup(
        "edgeSlot",
        [
            words([x[4 * i + j] for i, j in itertools.combinations(range(4), 2)], 14)
            for x in blocks(T["pairs"], 16)
        ],
        84,
    )
    aux = []
    for r, (i, j) in enumerate(blocks(T["primal"], 2)):
        off = T["offsets"][r]
        m = T["offsets"][r + 1] - off
        aux.append(i + (j << 11) + (off << 22) + (m << 38))
    s += lookup("wheelSlot", aux, 43)
    s += lookup(
        "arcSlot",
        [x + (a << 16) + (b << 27) for x, a, b in zip(T["arcs"], T["left"], T["right"])],
        38,
    )
    s += """
open Normalize.Sparse

def wheelBase (r : Fin 10643) : ℕ := (wheelSlot r.val >>> 22) &&& 65535

def wheelTerm (r : Fin 10643) (j : ℕ) : Bool × Fin 18430 :=
  let w := arcSlot (wheelBase r + j)
  ((w &&& 1) == 1, ⟨((w >>> 1) &&& 32767) % 18430, Nat.mod_lt _ (by decide)⟩)

def dualG : Graph (Fin 9215) (Fin 18430) (Fin 10643) where
  ends := ends
  wheel r := (List.range (wheelSlot r.val >>> 38)).map (wheelTerm r)

def dualC : Plan (Fin 9215) (Fin 18430) (Fin 10643) where
  parent t := ⟨(dualParents t.val &&& 16383) % 9215, Nat.mod_lt _ (by decide)⟩
  depth t := dualParents t.val >>> 14
  level e := dualSteps e.val &&& 255
  why e :=
    let a := dualSteps e.val >>> 8
    bif a == 0 then .tree else .wheel ⟨(a - 1) % 10643, Nat.mod_lt _ (by decide)⟩

def localData (t : Fin 9215) (j : Fin 4) : ℕ := (localPath t.val >>> (19*j.val)) &&& 524287

def dualD : Atlas (Fin 9215) (Fin 18430) (Fin 10643) (Fin 1428) where
  panels := panel
  pairs t j k :=
    let ix := k.val - 1 + (bif j.val == 0 then 0 else j.val + 1)
    ⟨((edgeSlot t.val >>> (ix*14)) &&& 16383) % 10643, Nat.mod_lt _ (by decide)⟩
  primal r :=
    let w := wheelSlot r.val
    (⟨(w &&& 2047) % 1428, Nat.mod_lt _ (by decide)⟩,
     ⟨((w >>> 11) &&& 2047) % 1428, Nat.mod_lt _ (by decide)⟩)
  left r j := ⟨((arcSlot (wheelBase r + j) >>> 16) &&& 2047) % 1428, Nat.mod_lt _ (by decide)⟩
  right r j := ⟨(arcSlot (wheelBase r + j) >>> 27) % 1428, Nat.mod_lt _ (by decide)⟩
  root := 0
  starRoot i := ⟨localRoot i.val % 9215, Nat.mod_lt _ (by decide)⟩
  starParent t j := ⟨(localData t j &&& 16383) % 9215, Nat.mod_lt _ (by decide)⟩
  starDepth t j := localData t j >>> 14

"""
    return s


def generate():
    s = header(
        ["Instance.Dual", "Instance.Stars", "Normalize.Certified"],
        "Local adjacency records and the tree and cyclic link witnesses.",
    )
    write("Atlas", s + face_tables() + extra_tables())
    deps = []
    for name, size, test, chunk in [
        ("step", 18430, "stepOk dualG dualC", 160),
        ("edges", 18430, "edgeOk dualG face", 160),
        ("tetra", 9215, "tetraOk dualG dualC dualD face", 64),
        ("vertex", 1428, "vertexOk dualD face", 192),
        ("wheel", 10643, "wheelOk dualG dualD face inc", 32),
    ]:
        s = (
            prolog(["Instance.Atlas"], "Kernel check of the " + name + " tables.")
            + "open Normalize.Sparse\n"
        )
        file = "Checked" + name.title()
        write(file, check(s, "dual_" + name, size, test, chunk=chunk))
        deps.append("Instance." + file)
    write(
        "DualChecks",
        header(deps, "Assembly of the dual graph checks.")
        + "open Normalize.Sparse Normalize Finset\n"
        + """
theorem concrete_dual
    {p : Fin 9215 → Fin 1428 → ℂ} {V : Submodule ℂ (Fin 1428 → ℂ)}
    (ht : Tetra p V)
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, face t j = i)
    (h2 : ∀ K : Finset (Fin 1428), K.card = 3 → (∃ t, K ⊆ supp (p t)) →
      (univ.filter fun u => K ⊆ supp (p u)).card = 2)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0) :
    DualData p ∧ Paired p ∧ Connected p :=
  data_of_checked dualG dualC dualD face inc ht hp h2 hinc
    dual_step dual_edges dual_tetra dual_vertex dual_wheel
""",
    )


faces()
cochains()
cochain_checks()
rows = pack_inc()
pack_dual()
pack_graph(rows)
generate()
d = ["Instance.Adjacency", "Graph"]
s = prolog(d, "Every neighbor bit is witnessed by a common tetrahedron.")
write("Neighborhood", check(s, "neighborhood", n, "Graph.adjCheck face inc adj", chunk=24))
s = prolog(d, "Each four-clique is a tetrahedron. No five-clique exists.")
write("Cliques", check(s, "cliques", n, "Graph.cliqueCheck face adj search", chunk=20))
s = prolog(d, "Closed stars in the protected zone.")
s += """
def protectedStar (i : Fin 132) : Bool :=
  Graph.patchCheck face inc adj (i.castLE (by decide))

"""
s = check(s, "around", 132, "protectedStar", chunk=6)
s += """
theorem patches (i : Fin 1428) (hi : i.val < 132) :
    Graph.patchCheck face inc adj i = true :=
  around ⟨i.val,hi⟩
"""
write("Patches", s)

assert {p.stem for p in where.glob("*.lean")} == checked | {"Geometry"}
print("Verified", len(checked), "generated source files. Geometry.lean is handwritten.")

def pivot_source():
    source, slot, level, vertex = pivots(F)
    s = """module

public import TensorFrontiers.TR10.Concrete.Plan
public import TensorFrontiers.TR10.Cubic.Instance.Faces

/-! A triangular certificate for one explicit list of 9215 coordinates. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Concrete

open Cubic.Instance Cubic.Verify

"""
    s += lookup("tagged", [a + (b << 14) + (d << 16) for a, b, d in zip(source, slot, level)])
    s += lookup("assigned", vertex)
    s += """
def plan : Plan 1428 9215 where
  seed := {12, 13, 18}
  source i := ⟨((tagged i.val &&& 16383) % 9215), Nat.mod_lt _ (by decide)⟩
  slot i := ⟨(tagged i.val >>> 14) % 4, Nat.mod_lt _ (by decide)⟩
  level i := tagged i.val >>> 16
  vertex t := ⟨assigned t.val % 1428, Nat.mod_lt _ (by decide)⟩

theorem seed_card : plan.seed.card = 3 := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
"""
    s = check(s, "pivots_valid", n, "plan.valid face", chunk=32)
    return s + "\nend TensorFrontiers.TR10.Concrete\n"


path = where.parents[1] / "Concrete" / "Pivots.lean"
if path.read_text(encoding="utf-8") != pivot_source():
    raise ValueError("Inconsistent coordinate selection")
print("MATCH Concrete.Pivots")
