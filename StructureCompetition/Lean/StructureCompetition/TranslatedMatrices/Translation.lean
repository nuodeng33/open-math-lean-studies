module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic

/-! Matrix translations in the ordinary monomial basis and the quantitative lower bound. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Space (n : ℕ) := Submodule ℝ (Vec n)

def move (n : ℕ) (t : ℝ) : Mat n := Matrix.of fun j i =>
  (i.val.choose j.val : ℝ)*t^(i.val-j.val)

def shift (A : Mat n) (t : ℝ) := move n t * A * (move n t)ᵀ

def pair (A : Mat n) (x y : Vec n) := x ⬝ᵥ A *ᵥ y

def quad (A : Mat n) (x : Vec n) := pair A x x

def support (A : Mat n) : Space n := LinearMap.range A.mulVecLin

def Perp (W : Space n) (x : Vec n) := ∀ w ∈ W, x ⬝ᵥ w = 0

def Lower (A : Mat n) (κ : ℝ) :=
  ∃ C ≥ (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ x : Vec n,
    -(C / t^κ) * (x ⬝ᵥ x) ≤ quad (shift A t) x

lemma support_rank (A : Mat n) : finrank ℝ (support A) = A.rank := A.finrank_range_mulVecLin

lemma move_zero : move n 0 = 1 := by
  ext i j
  rw [move,Matrix.of_apply,Matrix.one_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,zero_pow (Nat.sub_pos_of_lt h).ne',mul_zero]
  · simp
  rw [ite_eq_right h.ne',Nat.choose_eq_zero_of_lt h]
  simp

lemma pair_transpose (A : Mat n) (x y : Vec n) : pair A x y = pair Aᵀ y x := by
  rw [pair,pair,dotProduct_mulVec y,vecMul_transpose,dotProduct_comm]

lemma pair_symm {A : Mat n} (h : A.IsSymm) (x y : Vec n) : pair A x y = pair A y x := by
  rw [pair_transpose,h.eq]

theorem pair_shift (A : Mat n) (t : ℝ) (x y : Vec n) :
    pair (shift A t) x y = pair A ((move n t)ᵀ *ᵥ x) ((move n t)ᵀ *ᵥ y) := by
  rw [pair,shift,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,pair,
    mulVec_transpose (move n t) x]

lemma pair_scale (A : Mat n) (r s : ℝ) (x y : Vec n) :
    pair A (r • x) (s • y) = r*s*pair A x y := by
  rw [pair,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,pair]

lemma quad_scale (A : Mat n) (r : ℝ) (x : Vec n) :
    quad A (r • x) = r^2 * quad A x := by rw [quad,pair_scale,quad,sq]

lemma pair_left_zero {A : Mat n} {x : Vec n} (h : Perp (support A) x) (y : Vec n) :
    pair A x y = 0 := h _ ⟨y,rfl⟩

lemma psd_iff {A : Mat n} (h : A.IsSymm) : A.PosSemidef ↔ ∀ x, 0 ≤ quad A x := by
  have hh : A.IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,h.eq]
  simp only [posSemidef_iff_dotProduct_mulVec,hh,true_and,star_trivial]
  rfl

def polynomial (x : Vec n) : Polynomial ℝ :=
  ∑ i : Fin n, Polynomial.monomial i.val (x i)

open Polynomial in
theorem actual_move (t : ℝ) (x : Vec n) (j : Fin n) :
    (move n t *ᵥ x) j = ((polynomial x).comp (X + C t)).coeff j.val := by
  rw [← taylor_apply,polynomial,map_sum,finsetSum_coeff]
  rw [mulVec,dotProduct]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [taylor_coeff,hasseDeriv_monomial,eval_monomial,move,Matrix.of_apply]
  ring

end

end StructureCompetition.TranslatedMatrices
