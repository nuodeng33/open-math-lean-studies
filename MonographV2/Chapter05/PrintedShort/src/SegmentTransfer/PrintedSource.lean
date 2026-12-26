import SegmentTransfer.TemplateBridge
import Mathlib.LinearAlgebra.Matrix.Block

/-! The printed V table uses the original seed 1234. These are independent
source checks. The sparse witnesses used for the budget construction use
other fixed coefficients and have separate names. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource
open Polynomial TemplateCore TemplateVerify TemplateBridge KronMat
open _root_.MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker

def next (s : ℕ) : ℕ := (48271 * s) % 2147483647

def takeDraws : ℕ → ℕ → List ℕ × ℕ
  | 0, s => ([],s)
  | k+1, s =>
    let t := next s
    let rest := takeDraws k t
    (t % 1009 :: rest.1,rest.2)

structure Inputs where
  state : ℕ
  src : Array SrcGate
  tgt : Array TgtGate

def appendGate (q n : ℕ) (old : Inputs) : Inputs :=
  let A := takeDraws (q+1) old.state
  let a := takeDraws n A.2
  let B := takeDraws (q+1) a.2
  let b := takeDraws n B.2
  let C := takeDraws (q+1) b.2
  let c := takeDraws n C.2
  let D := takeDraws (q+1) c.2
  let d := takeDraws n D.2
  ⟨d.2,old.src.push ⟨n,A.1,B.1,a.1,b.1⟩,old.tgt.push ⟨n,C.1,D.1,c.1,d.1⟩⟩

def appendLayer (q n : ℕ) : ℕ → Inputs → Inputs
  | 0, w => w
  | k+1, w => appendLayer q n k (appendGate q n w)

noncomputable section

def widthAt (i : Fin 8) (s : ℕ) :=
  if hs : s < 7 then (table i).width ⟨s,hs⟩ else 0

def prefixWidth (i : Fin 8) : ℕ → ℕ
  | 0 => widthAt i 0
  | k+1 => prefixWidth i k + widthAt i (k+1)

def bound (i : Fin 8) : ℕ → ℕ
  | 0 => widthAt i 0
  | k+1 => (table i).cap / 2^(6-(k+1))

def source (i : Fin 8) : ℕ → Inputs
  | 0 => ⟨1234,#[],#[]⟩
  | k+1 => appendLayer (bound i (k+1) - bound i k) (prefixWidth i k)
      (widthAt i (k+1)) (source i k)

/-- Only the gate lists and widths occur in V. The auxiliary Schur routing
fields of TemplateSpec have no role in this source computation. -/
def printed (i : Fin 8) : TemplateSpec where
  rowIdx := i
  w := (table i).width
  cap := (table i).cap
  d := fun k => bound i k.val
  Ns := fun k => prefixWidth i k.val
  N := prefixWidth i 6
  u := widthAt i 6
  L := Segment.template i
  K := 0
  sizes := ((List.range (widthAt i 6)).map (Segment.initial i)).toArray
  owned := #[]
  rem := #[]
  owner := #[]
  srcGates := (source i 6).src
  tgtGates := (source i 6).tgt

def sourceMatrix (s : TemplateSpec) : Matrix (Fin s.N) (Fin s.N) (ZMod 1009) :=
  Matrix.of fun j k => (evalV (R := ZMod 1009) s j.val).coeff k.val

def printedDet : Fin 8 → ℕ := ![455,118,813,735,609,892,552,569]

def lowerOK (n : ℕ) (a : Array ℕ) : Bool :=
  (List.range n).all fun i =>
    ((lane (a.getD i 0) i) == 1) &&
      (List.range n).all fun j => decide (i < j → lane (a.getD i 0) j = 0)

def upperAt (n : ℕ) (b : Array ℕ) (i j : ℕ) :=
  chunkEntry n (b.getD (j / 16) 0) (j % 16) i

def upperOK (n : ℕ) (b : Array ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j => decide (j < i → upperAt n b i j = 0)

def diagProduct (n : ℕ) (b : Array ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => diagProduct n b k * upperAt n b k k

private lemma det_lower {n : ℕ} {a : Array ℕ} (h : lowerOK n a = true) :
    (matOfRows n n a).det = 1 := by
  simp only [lowerOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hl : (matOfRows n n a).IsLowerTriangular := by
    intro i j hij
    have he := (h i.val i.isLt).2 j.val j.isLt (show i.val < j.val from hij)
    simp only [matOfRows,he,Nat.cast_zero]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  exact Finset.prod_eq_one fun i _ => by simp only [matOfRows,(h i.val i.isLt).1,Nat.cast_one]

private lemma diag_eq (n : ℕ) (b : Array ℕ) (k : ℕ) :
    (diagProduct n b k : ZMod 1009) = ∏ i ∈ Finset.range k, (upperAt n b i i : ZMod 1009) := by
  induction k with
  | zero => simp [diagProduct]
  | succ k ih => rw [diagProduct,Nat.cast_mul,ih,Finset.prod_range_succ]

private lemma det_upper {n : ℕ} {b : Array ℕ} (h : upperOK n b = true) :
    (matOfChunks n n 16 b).det = (diagProduct n b n : ZMod 1009) := by
  simp only [upperOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have ht : (matOfChunks n n 16 b).IsUpperTriangular := by
    intro i j hij
    change (upperAt n b i.val j.val : ZMod 1009) = 0
    rw [h i.val i.isLt j.val j.isLt (show j.val < i.val from hij),Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular ht,diag_eq,← Fin.prod_univ_eq_prod_range]
  rfl

/-- Certificates check the actual source recursion, exact matrix product,
unit lower triangle, upper triangle, and the signed-free diagonal product. -/
theorem certify {s : TemplateSpec} {a b v : Array ℕ} {z : ℕ}
    (hn : s.N ≤ 256)
    (hw : checkSpecWellFormed s = true)
    (hv : evalVPack s s.N = v)
    (hm : checkMatMulEq s.N s.N s.N 16 a b v = true)
    (hl : lowerOK s.N a = true)
    (hu : upperOK s.N b = true)
    (hd : diagProduct s.N b s.N % 1009 = z) :
    (sourceMatrix s).det = (z : ZMod 1009) := by
  have hmat : matOfRows s.N s.N v = sourceMatrix s := by
    rw [← hv]
    ext j k
    exact coeff_evalVPack hn (specWellFormed_of_check hw) j.val j.isLt k.val k.isLt
  rw [← hmat,← matMul_eq_of_checkMatMulEq hm,Matrix.det_mul,det_lower hl,det_upper hu,one_mul]
  rw [← hd, ZMod.natCast_mod]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource
