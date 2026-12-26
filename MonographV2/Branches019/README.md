# Chapter 3 · Three exceptional hyperplanes in system 019

These candidate inputs address three restrictions of the balanced system. Each proof must rule out a common zero in every extension of the field with 31 elements. The system on the open set where all three factors are nonzero is a separate obligation. Even three successful branch replays would not settle system 019.

The variables in order are $d,x,f,h,v,u,t,s,r,c$. The [plan](Plan.json) fixes eleven generators from the original ReviewB archive and one additional generator in each case. The verifier unpacks all twelve and compares the exponent vectors and coefficients in the stated order.

| Case | Added equation | Lean inputs | Endpoint |
| --- | --- | --- | --- |
| [axis](Paths/axis.txt) | $x=0$ | [Generators](Lean/NW019Axis/Prepare.lean) | [Unit ideal and exclusion](Lean/NW019Axis/Final.lean) |
| [singular](Paths/singular.txt) | $11h+4d+8f+8v+2x+7=0$ | [Generators](Lean/NW019Singular/Prepare.lean) | [Unit ideal and exclusion](Lean/NW019Singular/Final.lean) |
| [zerof](Paths/zerof.txt) | $f=0$ | [Generators](Lean/NW019Zerof/Prepare.lean) | [Unit ideal and exclusion](Lean/NW019Zerof/Final.lean) |

Each restriction includes all intersections with the other two. All three use the original arithmetic development in [Chapter 3](../Chapter03/Lean/BReflection). The ZIP archives contain only Lean source files. In a fresh directory the path lists specify exactly which files to copy with their repository paths. For a full checkout, the commands below start at the repository root.

~~~sh
J=MonographV2/Branches019/replay.py
T=axis  # axis, singular or zerof
python3 -B "$J" --case "$T"
python3 -B MonographV2/Branches019/test_replay.py
python3 -B -u "$J" --case "$T" --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
~~~

The first command checks the source closure, equations and reversible partition of every interior block. The rejection tests require both cases. Only the last command runs Lean. Supply absolute paths to the Linux Lean 4.37.1 bin directory, the nine pinned Lake dependencies and a new output directory. Use different directories for the two jobs. Pass `--resume` to continue an interrupted job with the same driver, source and package versions.

The build uses trust zero and treats warnings as errors. Each interior block may be split only between a completed definition and lemma pair and the next pair. The last piece keeps the original module name. Reversing all partitions must recover every original byte. The runner verifies the object hashes, checks the declarations including private ones and runs the independent Lean checker. It requires both named theorems in each case. The exclusion theorem uses the first eleven rows in its premise and derives the twelfth from the stated linear condition.

~~~sh
python3 -B "$J" --read "$OUT" --part 0
python3 -B "$J" --read "$OUT" --part 1
python3 -B "$J" --case "$T" --verify "$OUT/Receipt.b64" --sha "$SHA256"
~~~

Part zero reports the digest and number of pieces. Read from 1 through that count, preserving the original base64 bytes. A partial run, a numerical check or an input check gives no kernel receipt.
