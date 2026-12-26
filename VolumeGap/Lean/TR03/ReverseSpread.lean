module

public import TR03.ReverseRows
public import TR03.ReverseGram
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A precision spectrum with selected active entries and a common
positive floor, and its exact realization in an arbitrary orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset
variable {ι κ β : Type*}

def spread [DecidableEq ι] [Fintype κ] (e : κ ↪ ι) (l : κ → ℝ) (i : ι) :=
  ∑ j, if i=e j then l j else 0

def inflate [DecidableEq ι] [Fintype κ] (e : κ ↪ ι) (l : κ → ℝ) (δ : ℝ) (i : ι) :=
  spread e l i + δ

variable [DecidableEq ι] [Fintype κ] {l : κ → ℝ} {δ : ℝ}

theorem active (e : κ ↪ ι) (l : κ → ℝ) (δ : ℝ) (j : κ) :
    inflate e l δ (e j) = l j + δ := by
  classical
  simp [inflate,spread,e.injective.eq_iff]

theorem inactive (e : κ ↪ ι) (l : κ → ℝ) (δ : ℝ) {i : ι}
    (hi : i ∉ univ.map e) : inflate e l δ i = δ := by
  have hn : ∀ j, i ≠ e j := fun j h => hi (mem_map.mpr ⟨j,mem_univ _,h.symm⟩)
  simp [inflate,spread,hn]

theorem inflated_pos (e : κ ↪ ι) (hl : Positive l) (hd : 0 < δ) :
    Positive (inflate e l δ) := by
  intro i
  refine add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => ?_) hd
  split
  · exact (hl j).le
  exact le_rfl

variable [Fintype ι]

def frame (e : κ ↪ ι) (V : Ortho ι) : Matrix ι κ ℝ := V.valᵀ.submatrix id e

variable [DecidableEq κ]

omit [Fintype κ] in
theorem frame_columns (e : κ ↪ ι) (V : Ortho ι) : (frame e V)ᵀ * frame e V = 1 := by
  have h := congrArg (fun A : Sq ι => A.submatrix e e) (orth' V)
  change (V.val * V.valᵀ).submatrix e e = (1 : Sq ι).submatrix e e at h
  rw [Matrix.submatrix_one _ e.injective] at h
  exact h

theorem spread_gram (e : κ ↪ ι) (l : κ → ℝ) (V : Ortho ι) :
    gram (spread e l) V = frame e V * diagonal l * (frame e V)ᵀ := by
  ext i j
  rw [gram_weight,weight,Matrix.mul_apply]
  simp only [spread,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [frame,ite_mul,mul_comm (l t)]

theorem inflated_block [Fintype β] [DecidableEq β] (e : κ ↪ ι) (l : κ → ℝ)
    (δ : ℝ) (V : Ortho ι) (f : β ↪ ι) :
    (gram (inflate e l δ) V).submatrix f f =
      (frame e V).submatrix f id * diagonal l * ((frame e V).submatrix f id)ᵀ
        + δ • (1 : Sq β) := by
  have he : gram (inflate e l δ) V =
      frame e V * diagonal l * (frame e V)ᵀ + δ • (1 : Sq ι) := by
    have h := gram_shift (spread e l) V (-δ)
    simp only [sub_neg_eq_add,neg_smul,spread_gram] at h
    exact h
  rw [he,← Matrix.submatrix_one _ f.injective]
  rfl

omit [Fintype ι] in
theorem pad_diagonal (S : Finset ι) (l : ι → ℝ) :
    inc S * diagonal (fun j : S => l j.val) * (inc S)ᵀ =
      diagonal (fun j => if j ∈ S then l j else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,inc,Matrix.of_apply,transpose_apply]
  have he := sum_finset_coe (fun t =>
    (if i=t then (1:ℝ) else 0) * l t * (if j=t then 1 else 0)) S
  refine he.trans ?_
  by_cases h : i = j
  · subst j
    simp [ite_mul,mul_ite]
  simp [h,ite_mul,mul_ite]

end TR03.Reverse
