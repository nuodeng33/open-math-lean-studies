# PolygonXC Palomar adaptation
Original paper DOI 10.5281/zenodo.25666351 (v1); original source snapshot
fb39ea540f57f26c4fd22ac386cad83e9af86ec9, latest checked revision
8e6111dbd4739224b71365a942ced66514490c6c. All 64 original module source hashes
match the DOI archive, latest Git and original strict/fresh verification record.
Lean 4.37.1 and Mathlib 58f6e1ab are fixed.

The independent Mathlib-only Challenge contains 43 exact original theorem declarations
with placeholders only in the Challenge. The proof-side statement core relocates the
65 original transparent definitions/notation, preserving all original proof bodies
and statements. One Fin-index proof inside mark is written as an equivalent explicit
Mathlib proof rather than the omega tactic's module-private generated helper;
a separate literal rfl theorem verified the original mark expression is unchanged.
No new mathematical premise or implementation hole is introduced.

All 66 proof modules (64 original + core + solution) have passed strict trust=0,
warning-as-error compilation and the actual independent stock leanchecker.
The original full axiom/proof-dependency audit passes, including all 93 original
required proof-dependency edges, and all 43 original root theorems have only the three
standard Lean axioms. The complete untruncated stock Challenge and Solution exports
were re-hash-verified (157699305 and 259807118 bytes); the actual stock LeanExport
parser reconstructed 30285 and 41268 declarations. The actual stock Lake.Check.compareAt
and Lake.Check.checkAxioms passed both complete exports. This local comparison is not
Palomar's entire hosted sandboxed full workflow. The independent per-project kernel checks
passed; the hosted default kernel, Con-Ron and Nanoda remain to be executed by the official
preflight. No sandbox requirements were bypassed.

Formal Conjectures original definitions and associated notices retain their Apache-2.0
license and attribution (LICENSE-FormalConjectures). The paper retains CC BY 4.0.
The responsible author has confirmed authority to publish the new and included code
under Apache-2.0, retaining the attribution and prior licensing of upstream material
and the two monograph modules. See LICENSE-SCOPE.md. No registry submission has
been made.
