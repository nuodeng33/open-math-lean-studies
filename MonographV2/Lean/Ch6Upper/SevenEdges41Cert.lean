module

public import Ch6Upper.SevenEdges41Data

/-! Zero-Mathlib single-pass modular jet & rank-42 kernel verifier for Leaf C. -/

@[expose] public section

namespace Ch6Upper.SevenEdges

abbrev RawForm := List (Nat × Option Nat)
abbrev RawWord := List (RawForm × RawForm)

def pAddMod (p : Nat) : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], b => b
  | a, [] => a
  | (va, ga) :: xs, (vb, gb) :: ys =>
    let rec gAdd : List Nat → List Nat → List Nat
      | [], h => h
      | g, [] => g
      | x :: gs, y :: hs => ((x + y) % p) :: gAdd gs hs
    (((va + vb) % p), gAdd ga gb) :: pAddMod p xs ys

def gScaleMod (p c : Nat) (g : List Nat) : List Nat :=
  if c == 0 then [] else g.map (fun x => (c * x) % p)

def gAddMod (p : Nat) : List Nat → List Nat → List Nat
  | [], h => h
  | g, [] => g
  | x :: gs, y :: hs => ((x + y) % p) :: gAddMod p gs hs

def jetMulMod (p : Nat) (a b : Nat × List Nat) : Nat × List Nat :=
  ((a.1 * b.1) % p, gAddMod p (gScaleMod p b.1 a.2) (gScaleMod p a.1 b.2))

def pScaleJetMod (p : Nat) (c : Nat × List Nat) (q : List (Nat × List Nat)) : List (Nat × List Nat) :=
  q.map (jetMulMod p c)

def pMulJetMod (p : Nat) : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _ => []
  | x :: xs, ys => pAddMod p (pScaleJetMod p x ys) ((0, []) :: pMulJetMod p xs ys)

def jetUnitNat : Nat → List Nat
  | 0 => [1]
  | k + 1 => 0 :: jetUnitNat k

def jetParamMod (p : Nat) (ws : List Nat) (k : Nat) : Nat × List Nat :=
  if k < 45 then ((ws.getD k 0) % p, jetUnitNat k) else (0, [])

def combineJetMod (p : Nat) (ws : List Nat) (u : List (List (Nat × List Nat))) :
    RawForm → List (Nat × List Nat)
  | [] => []
  | (k, none) :: t => pAddMod p (u[k]?.getD []) (combineJetMod p ws u t)
  | (k, some i) :: t =>
    pAddMod p (pScaleJetMod p (jetParamMod p ws i) (u[k]?.getD [])) (combineJetMod p ws u t)

def runJetMod (p : Nat) (ws : List Nat) (out : RawForm) :
    RawWord → List (List (Nat × List Nat)) → List (Nat × List Nat)
  | [], u => combineJetMod p ws u out
  | (l, r) :: t, u =>
    runJetMod p ws out t (pMulJetMod p (combineJetMod p ws u l) (combineJetMod p ws u r) :: u)

def rawWord41 : RawWord := [
  ([(0, none)], [(0, none)]),
  ([(0, none), (1, some 0)], [(0, none), (1, some 1)]),
  ([(0, none), (2, some 2), (1, some 3)], [(2, none)]),
  ([(0, none), (3, some 4), (2, some 5), (1, some 6)],
   [(1, none), (3, some 7), (2, some 8)]),
  ([(0, none), (4, some 9), (3, some 10), (2, some 11), (1, some 12)],
   [(0, none), (4, some 13), (3, some 14), (2, some 15), (1, some 16)]),
  ([(0, none), (5, some 17), (4, some 18), (3, some 19), (2, some 20), (1, some 21)],
   [(0, none), (5, some 22), (4, some 23), (3, some 24), (2, some 25), (1, some 26)]),
  ([(0, none), (6, some 27), (5, some 28), (4, some 29), (3, some 30), (2, some 31), (1, some 32)],
   [(3, none), (6, some 33), (5, some 34), (4, some 35)])
]

def rawOut41 : RawForm := [
  (8, some 44),
  (7, some 36), (6, some 37), (5, some 38), (4, some 39),
  (3, some 40), (2, some 41), (1, some 42), (0, some 43)
]

def evalWord41JetsMod (p : Nat) (ws : List Nat) : List (Nat × List Nat) :=
  runJetMod p ws rawOut41 rawWord41 [[(0, []), (1, [])], [(1, [])]]

def computeSubJacCoeffMod (p : Nat) (ws : List Nat) : List (List Nat) :=
  (evalWord41JetsMod p ws).map fun j =>
    pivotCols42List.map fun c => j.2.getD c 0

def checkTranspose (m mT : List (List Nat)) : Bool :=
  m.length == 42 && mT.length == 42 &&
  (List.range 42).all fun i =>
    let row := m.getD i []
    row.length == 42 &&
    (List.range 42).all fun j =>
      (mT.getD j []).getD i 0 == row.getD j 0

def dotNat (a b : List Nat) : Nat :=
  (a.zipWith (· * ·) b).foldl (· + ·) 0

def checkEvalTransposeMod (p : Nat) (cMatT eMatT : List (List Nat)) : Bool :=
  eMatT.length == 42 &&
  (List.range 42).all fun x =>
    let xpows := (List.range 42).map fun d => (x ^ d) % p
    (List.range 42).all fun col =>
      (dotNat xpows (cMatT.getD col [])) % p == (eMatT.getD col []).getD x 0

def checkMulIdMod (p : Nat) (invA matBT : List (List Nat)) : Bool :=
  invA.length == 42 && matBT.length == 42 &&
  (List.range 42).all fun i =>
    let rowA := invA.getD i []
    (List.range 42).all fun j =>
      let colB := matBT.getD j []
      let target := if i == j then 1 else 0
      (dotNat rowA colB) % p == target

theorem subJacC127_eq : computeSubJacCoeffMod 127 ws127List = subJacC127List := by
  decide +kernel

theorem subJacCT127_ok : checkTranspose subJacC127List subJacCT127List = true := by
  decide +kernel

theorem subJacET127_ok : checkEvalTransposeMod 127 subJacCT127List subJacET127List = true := by
  decide +kernel

theorem invC127_ok : checkMulIdMod 127 invCoeff127List subJacCT127List = true := by
  decide +kernel

theorem invE127_ok : checkMulIdMod 127 invEval127List subJacET127List = true := by
  decide +kernel

theorem lead127_mod_ok :
    ((evalWord41JetsMod 127 ws127List).getD 41 (0, [])).1 = 61 := by
  decide +kernel

theorem subJacC257_eq : computeSubJacCoeffMod 257 ws257List = subJacC257List := by
  decide +kernel

theorem subJacCT257_ok : checkTranspose subJacC257List subJacCT257List = true := by
  decide +kernel

theorem subJacET257_ok : checkEvalTransposeMod 257 subJacCT257List subJacET257List = true := by
  decide +kernel

theorem invC257_ok : checkMulIdMod 257 invCoeff257List subJacCT257List = true := by
  decide +kernel

theorem invE257_ok : checkMulIdMod 257 invEval257List subJacET257List = true := by
  decide +kernel

theorem lead257_mod_ok :
    ((evalWord41JetsMod 257 ws257List).getD 41 (0, [])).1 = 55 := by
  decide +kernel

end Ch6Upper.SevenEdges
