# Replay of the completed first pencil inputs

The [selection](Selection.json) lists 756 completed modules and the
recursive fingerprints of their 1,615 dependencies, including these
modules. The identifiers come from the successful portion of
[the joint build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52165278057).
Every selected import must be present in the same pinned closure.

Four separate jobs run the stock Lean 4.37.1 checker. The two parts
called even and odd interleave the sorted integer projection files.
These part names refer only to scheduling. They make no claim about
the parity of a degree. Each job verifies the hashes of all its inputs
and outputs and uses a separate directory containing only that import
closure. The [program](first.py) validates successful checker logs
against the explicit set of target names.

~~~sh
python3 -B MonographV2/FirstKernel/first.py
~~~

This intermediate replay leaves the conclusion and downstream modules
for the joint proof.
