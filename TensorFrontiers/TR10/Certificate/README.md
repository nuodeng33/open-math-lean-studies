# Reading the TR-10 witness

The entries are rational. Both approximation problems allow arbitrary complex data. All indices in the scripts are zero based.

## Query an entry

Run these commands in this directory with Python 3.11 or newer. They use the standard library. Each command computes a single entry without allocating a dense tensor.

```sh
python3 coordinates.py 1 77 156
python3 coordinates.py 19 77 156
python3 coordinates.py 0 77 156
python3 coordinates.py --ambient 0 3 6
python3 coordinates.py --rows
```

The first three answers are `27/2`, `-33`, and `21`. The fourth is `27/2` in the original coordinates. The last command prints the entire restriction as a JSON list.

## Coordinate conventions

The original cubic has 1428 vertex coordinates followed by 9215 auxiliary coordinates, one per oriented tetrahedron. With two or three auxiliary indices the entry is zero. With exactly one auxiliary index \(1428+t\) the entry at the other two indices \(i,j\) is \(p_{t,i}p_{t,j}\), using the signed cofactor column. For three vertex indices, `value` in [coordinates.py](coordinates.py) computes the symmetric degree-three coefficient with exact fractions. The sum over the six permutations counts multiplicity for repeated indices.

The concise cubic has 9215 coordinates. Start with vertices 12, 13, and 18 marked. Scan the faces in file order repeatedly. When a face has a single unmarked vertex, mark it immediately and assign it that face. In slot \(t\) retain the assigned vertex if there is one, and otherwise retain auxiliary coordinate \(1428+t\). This keeps 1425 vertex coordinates and 7790 auxiliary coordinates. Use exactly the same list in all three slots.

[Plan.lean](../../Lean/TensorFrontiers/TR10/Concrete/Plan.lean) checks the order of introduction, [Basis.lean](../../Lean/TensorFrontiers/TR10/Concrete/Basis.lean) proves independence, and [Concrete.lean](../../Lean/TensorFrontiers/TR10/Concrete.lean) proves preservation of every border threshold in both models.

## Reproduce the finite checks

```sh
python3 check.py frame.json
python3 coefficients.py frame.json
python3 reproduce.py
python3 coordinates.py
```

Keep Python assertions enabled. The scripts check the following data.

- [frame.json](frame.json) stores oriented tetrahedra, sparse edge data, and vertex labels. Its SHA-256 is `ac638d7808b047b3cb95f4bf0025d992e8f2debbc1896a7bb8690e75ace71e0c`.
- [vertices.json](vertices.json) gives the vertex ordering used to reconstruct the auxiliary graph tables. Its SHA-256 is `95638c6b6da79e9dcab70684f21ee4563962d9ee1adcf915f51144cd2c7c411b`.
- [check.py](check.py) checks the incidences, local restrictions, and the signed integer identities. [coefficients.py](coefficients.py) sums the rational coefficients independently. It checks four vanishing arrays, three mixed entries, and twelve periods.
- [dual_tables.py](dual_tables.py) derives the incidence witnesses. [reproduce.py](reproduce.py) reconstructs 19 files in `Cubic/Instance` plus `Concrete/Pivots.lean` in memory and compares them with the checked-in Lean sources. It never changes the sources.
- [coordinates.py](coordinates.py) tests the fixed restriction and three sample entries.

The formal theorem uses Lean literals and proofs by kernel reduction. None of the Python outputs are imported into Lean. Run the [full verifier](../../Lean/verify.py) for the arguments about arbitrary approximating sequences and exact ranks.
