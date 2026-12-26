# The 9215-coordinate cubic as sparse rational entries

[Download the array](tr10-9215.jsonl.gz) or regenerate it from the [defining cochains](../Certificate/frame.json). The file is a gzip stream of JSON Lines. Every line is an array of five integers `[i,j,k,u,v]`, recording the nonzero **tensor entry** \(T_{ijk}=u/v\) with \(0\le i\le j\le k<9215\) and \(v>0\). The rows are lexicographically ordered by the triple. All permutations have the same entry. Every missing triple represents zero.

The file contains 117,890 sorted triples and 569,697 ordered nonzero entries. For a coefficient of the commutative cubic \(T(z,z,z)\), multiply the entry by 1, 3 or 6 according as the triple has one, two or three distinct indices.

## Read a single entry

For random access from the cochains, use [coordinates.py](../Certificate/coordinates.py). For streaming access to the array, run this example from the present directory.

```python
from fractions import Fraction
import gzip
import json

with gzip.open("tr10-9215.jsonl.gz", "rt", encoding="ascii") as source:
    for line in source:
        i, j, k, u, v = json.loads(line)
        if (i, j, k) == (1, 77, 156):
            print(Fraction(u, v))  # 27/2
            break
```

## Reproduce the expansion

```sh
python3 -B expand.py
python3 -B check.py
```

The first program forms the symmetric entries directly and checks them at 43 positions against the single-entry routine. To save a new compressed file, run `python3 -B expand.py --output copy.jsonl.gz` with a new filename. The second program expands the diagonal polynomial independently and compares **every** coefficient, including multiplicities, with the compressed file. The two calculations use rational arithmetic in the Python standard library.

The SHA-256 of the uncompressed ASCII stream with LF line endings is `4a99da882beb96899ae0e070c1ba36fe1bc263d1d4f510e71fe19018fe85073d`.

## Check the flattening without the cochains

Run `python3 -B minor.py` in this directory. It needs only the compressed array.

Form the matrix with rows \(i\) and columns given by unordered pairs \(\{j,k\}\), allowing equal indices. Let \(V\) consist of the 1,425 indices occurring at least twice in a nonzero triple. Write \(J\) for the other 7,790 indices. The program checks that every nonzero entry involving \(J\) contains exactly one such index and is an integer.

Use rows \(V,J\) and select columns of types \(J\times V\) and \(V\times V\) in this order. The resulting maximal minor has the form

\[
\begin{pmatrix}A&H\\0&B\end{pmatrix}.
\]

The program chooses the columns by sparse elimination and rechecks the two selected square blocks using row operations. In pivot order, the integer determinants of \(A,B\) have residues 193201278 and 805052115 modulo 2147483647. Their product has residue 145727535. Every modular inverse used in elimination is checked. The possibly rational block \(H\) drops out of the determinant.

The nonzero product proves that this minor is nonsingular over \(\mathbb C\). Every rank-one summand contributes a matrix of rank at most one and vanishing minors are preserved under limits. Thus the ordinary border rank of the exported array is at least 9215.

## Verification boundary

The [Lean theorem](../../Lean/TensorFrontiers/TR10/Concrete.lean) concerns the cubic defined by the cochains and the explicit coordinate restriction. Its proof does not import or evaluate this file. The equivalence of this data export with the defining formulas was checked in Python. The rank proof can be replayed independently with [verify.py](../../Lean/verify.py).
