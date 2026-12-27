module

public import RA18.SparseUniversalPrices
public import RA18.ComplementIdentity
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior with positive index at most one forces a large price direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable {κ : Type} [Fintype κ] {F : Matrix ι (Fin r) ℝ} {G : Matrix κ (Fin r) ℝ}

theorem projected {u b : ι → ℝ} {q : κ → ℝ} (hu : sq u = 1)
    (hs : ∀ v, u ⬝ᵥ v = 0 → ∃ x, F *ᵥ x = v ∧ sq (G *ᵥ x) ≤ sq v)
    (he : ∀ x, b ⬝ᵥ (F *ᵥ x) + q ⬝ᵥ (G *ᵥ x) = 0) :
    sq b ≤ (u ⬝ᵥ b)^2 + sq q := by
  let v := b - (u ⬝ᵥ b) • u
  have hv : u ⬝ᵥ v = 0 := by
    rw [show v = b - _ from rfl,dotProduct_sub,dotProduct_smul,← sq_dot,hu,
      smul_eq_mul,mul_one,sub_self]
  have he₁ : sq v = b ⬝ᵥ v := by
    rw [sq_dot]
    conv_lhs => lhs;unfold v
    rw [sub_dotProduct,smul_dotProduct,hv,smul_zero,sub_zero]
  have he₂ : sq v = sq b - (u ⬝ᵥ b)^2 := by
    rw [he₁,show v = b - _ from rfl,dotProduct_sub,dotProduct_smul,
      dotProduct_comm b u,← sq_dot,smul_eq_mul,pow_two]
  suffices sq v ≤ sq q by linarith only [he₂,this]
  obtain ⟨x,hx,hg⟩ := hs v hv
  have hz := he x
  rw [hx,← he₁,add_eq_zero_iff_eq_neg] at hz
  rcases (sq_nonnegative v).eq_or_lt with h|hp
  · exact h.symm.trans_le (sq_nonnegative q)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_two]
  have hh : (q ⬝ᵥ (G *ᵥ x))^2 ≤ sq q * sq (G *ᵥ x) :=
    sum_mul_sq_le_sq_mul_sq univ q (G *ᵥ x)
  exact (show (sq v)^2 = (q ⬝ᵥ (G *ᵥ x))^2 by rw [hz,neg_sq]).le.trans
    (hh.trans (mul_le_mul_of_nonneg_left hg (sq_nonnegative _)))

variable [DecidableEq ι]

def left (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) :=
  cut (scaled A w) I

def right (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) :=
  cut (scaled A (fun i => 1-w i)) Iᶜ

omit [Fintype ι] [DecidableEq ι] in
theorem left_eval (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι)
    (x : Fin r → ℝ) (i : I) :
    (left A w I *ᵥ x) i = Real.sqrt (w i.val) * (A *ᵥ x) i.val :=
  scaled_apply A w x i.val

theorem right_eval (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι)
    (x : Fin r → ℝ) (j : ↥Iᶜ) :
    (right A w I *ᵥ x) j = Real.sqrt (1-w j.val) * (A *ᵥ x) j.val :=
  scaled_apply A (fun j => 1-w j) x j.val

namespace Data
variable (Q : Data A w)

include Q in
theorem inject (I : Finset ι) (x) (hx : left A w I *ᵥ x = 0)
    (hy : right A w I *ᵥ x = 0) : x = 0 := by
  apply Q.hm.full
  rw [mulVec_zero]
  funext i
  by_cases hi : i ∈ I
  · have hh := congrFun hx ⟨i,hi⟩
    rw [left_eval] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.mpr (Q.hm.pos i)).ne'
  have hh := congrFun hy ⟨i,mem_compl.mpr hi⟩
  rw [right_eval] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (Real.sqrt_pos.mpr (sub_pos.mpr (below_one Q.hm.pos Q.budget i))).ne'

include Q in
theorem slack (I : Finset ι) (x) :
    gap A w Iᶜ x = sq (right A w I *ᵥ x) - sq (left A w I *ᵥ x) := by
  rw [gap_parts Q.hm.pos (below_one Q.hm.pos Q.budget),compl_compl]
  simp only [sq,right_eval,left_eval]
  exact congrArg₂ (· - ·) (sum_attach Iᶜ (fun i => (headPart w (A *ᵥ x) i)^2)).symm
    (sum_attach I (fun i => (tailPart w (A *ᵥ x) i)^2)).symm

include Q in
theorem grows (hc : I.card = r) : ∃ x, sq (left A w I *ᵥ x) < sq (right A w I *ᵥ x) := by
  obtain ⟨x,hx,hg⟩ := Q.hm.lost I hc
  refine ⟨x,sub_pos.mp ?_⟩
  rw [← Q.slack]
  by_contra! h
  have hh (i : ι) : ((A *ᵥ x) i)^2 ≤ cost A w x := by
    by_cases hi : i ∈ I
    · exact (single_le_sum (f := fun a => ((A *ᵥ x) a)^2)
        (fun a _ => sq_nonneg _) hi).trans (sub_nonpos.mp hg)
    exact (single_le_sum (f := fun a => ((A *ᵥ x) a)^2)
      (fun a _ => sq_nonneg _) (mem_compl.mpr hi)).trans (sub_nonpos.mp h)
  have ht : cost A w x ≤ (∑ i, w i) * cost A w x := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (Q.hm.pos i).le
  exact (mul_lt_of_lt_one_left (cost_pos Q.hm.full Q.hm.pos hx) Q.budget).not_ge ht

theorem relation (I : Finset ι) (S : Tests A w) (x : Fin r → ℝ) :
    (fun i : I => Q.b i.val S) ⬝ᵥ (left A w I *ᵥ x) +
    (fun j : ↥Iᶜ => Q.q j.val S) ⬝ᵥ (right A w I *ᵥ x) = 0 := by
  have hw (i : ι) := Real.sqrt_pos.mpr (Q.hm.pos i)
  have ht (i : ι) := Real.sqrt_pos.mpr (sub_pos.mpr (below_one Q.hm.pos Q.budget i))
  have he := Q.witness S x
  rw [← sum_add_sum_compl I] at he
  refine Eq.trans ?_ he
  simp only [dotProduct]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← sum_attach I]
    refine sum_congr rfl fun i _ => ?_
    rw [left_eval,b,← mul_assoc,div_mul_cancel₀ _ (hw i.val).ne']
  rw [← sum_attach Iᶜ]
  refine sum_congr rfl fun j _ => ?_
  rw [right_eval,q,← mul_assoc,div_mul_cancel₀ _ (ht j.val).ne']

end Data

end RA18.Weight.Universal
