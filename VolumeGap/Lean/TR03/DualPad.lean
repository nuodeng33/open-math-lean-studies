module

public import TR03.DualReading
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

def pad (e : ι ↪ ν) (l : ι → ℝ) (i : ν) :=
  ∑ j, if e j = i then l j else 0

def place (e : ι ↪ ν) : Matrix ν ι ℝ :=
  Matrix.of fun i j => if e j = i then 1 else 0

omit [DecidableEq ι] [Fintype ν] in
theorem pad_at (e : ι ↪ ν) (l : ι → ℝ) (j : ι) :
    pad e l (e j) = l j := by
  classical
  simp [pad,e.injective.eq_iff]

omit [DecidableEq ι] [Fintype ν] in
theorem pad_nn (e : ι ↪ ν) {l : ι → ℝ} (hl : Positive l) (i : ν) :
    0 ≤ pad e l i := by
  unfold pad
  refine sum_nonneg fun j _ => ?_
  split
  · exact (hl j).le
  exact le_rfl

omit [Fintype ι] in
theorem place_iso (e : ι ↪ ν) : (place e)ᵀ * place e = 1 := by
  ext i j
  simp [Matrix.mul_apply,place,Function.swap,Matrix.one_apply,e.injective.eq_iff,eq_comm]

omit [Fintype ν] in
theorem pad_diag (e : ι ↪ ν) (l : ι → ℝ) :
    diagonal (pad e l) = place e * diagonal l * (place e)ᵀ := by
  ext i j
  rw [diagonal_apply,Matrix.mul_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : e k = i <;> simp [mul_diagonal,place,h]
  rw [ite_eq_right he]
  symm
  apply sum_eq_zero
  intro k _
  by_cases h : e k = i
  · simp [mul_diagonal,place,h,he]
  simp [mul_diagonal,place,h]

theorem expand (e : ι ↪ ν) {l : ι → ℝ} (hl : Positive l) (V : Ortho ν) :
    ∃ U : Matrix ν ι ℝ, Uᵀ*U=1 ∧ gram (pad e l) V = U * rootDiag l * (U*rootDiag l)ᵀ := by
  refine ⟨V.valᵀ * place e,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V.val,orth',
        Matrix.one_mul,place_iso]
  rw [gram,pad_diag,transpose_mul,transpose_mul,root_sym,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rootDiag l),root_gram hl]

omit [DecidableEq ι] in
theorem expand_y (e : ι ↪ ν) {l : ι → ℝ} (hl : Positive l)
    {r : ℕ} (hr : r ≤ Fintype.card ι) {t : ℝ} (ht : 0 < t) :
    Positive (fun i => pad e l i + t) ∧ y r l ≤ y r (fun i => pad e l i + t) := by
  let u := fun i => pad e l i + t
  have hu : Positive u := fun i => add_pos_of_nonneg_of_pos (pad_nn e hl i) ht
  refine ⟨hu,mul_le_mul_of_nonneg_left (le_trans ?_ (rho_embed e u hr hu)) (by positivity)⟩
  apply rho_mono hl (fun i => hu (e i)) _ _ (by rwa [card_univ])
  intro i _
  change l i ≤ pad e l (e i) + t
  rw [pad_at]
  exact le_add_of_nonneg_right ht.le

end TR03.Dual
