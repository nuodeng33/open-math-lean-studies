module

public import RA18.SparseSplitMove
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Two copies of a chosen row have opposite perturbations and half
the original weight. The extra covariance is positive semidefinite. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Split
open Matrix Finset Filter Topology
variable {ι : Type} [DecidableEq ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset (Option ι)} {i : ι}
  {h : Fin r → ℝ}

def old (i : ι) : Option ι → ι := fun a => a.getD i

def signAt (i : ι) : Option ι → ℝ
  | none => 1
  | some j => if j = i then -1 else 0

def rows (A : Matrix ι (Fin r) ℝ) (i : ι) (h : Fin r → ℝ) (s : ℝ) :
    Matrix (Option ι) (Fin r) ℝ :=
  Matrix.of fun a k => A (old i a) k + signAt i a * s * h k

def budget (w : ι → ℝ) (i : ι) : Option ι → ℝ
  | none => w i/2
  | some j => if j = i then w i/2 else w j

theorem budget_pos (hw : ∀ j, 0 < w j) (i : ι) : ∀ j, 0 < budget w i j := by
  intro j
  cases j with
  | none => exact half_pos (hw i)
  | some j =>
    by_cases hj : j = i
    · simpa [budget,hj] using half_pos (hw i)
    simpa [budget,hj] using hw j

theorem row_eq (A : Matrix ι (Fin r) ℝ) (i : ι) (h : Fin r → ℝ) (s : ℝ)
    (x : Fin r → ℝ) (a : Option ι) :
    (rows A i h s *ᵥ x) a = (A *ᵥ x) (old i a) + signAt i a*s*(h ⬝ᵥ x) := by
  simp only [mulVec,dotProduct,rows,of_apply,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem sign_zero {a : Option ι} (h : old i a ≠ i) : signAt i a = 0 := by
  cases a with
  | none => exact (h rfl).elim
  | some j => exact ite_eq_right h

theorem sign_sq {a : Option ι} (h : old i a = i) : signAt i a ^ 2 = 1 := by
  cases a with
  | none => simp [signAt]
  | some j =>
    change j = i at h
    simp [signAt,h]

variable [Fintype ι]

theorem budget_sum (w : ι → ℝ) (i : ι) :
    ∑ j, budget w i j = ∑ j, w j := by
  rw [Fintype.sum_option,← sum_erase_add _ (fun j => budget w i (some j)) (mem_univ i),
    ← sum_erase_add _ w (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, budget w i (some j)) = ∑ j ∈ univ.erase i, w j :=
    sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he]
  simp only [budget,↓reduceIte]
  ring

theorem cost_rows (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (i : ι) (h : Fin r → ℝ) (s : ℝ) (x : Fin r → ℝ) :
    cost (rows A i h s) (budget w i) x = cost A w x + w i*s^2*(h ⬝ᵥ x)^2 := by
  let f := fun a => budget w i a * ((rows A i h s *ᵥ x) a)^2
  let g := fun j => w j * ((A *ᵥ x) j)^2
  have he : (∑ j ∈ univ.erase i, f (some j)) = ∑ j ∈ univ.erase i, g j := by
    refine sum_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    simp [f,g,row_eq,signAt,budget,old,hn]
  change (∑ a, f a) = (∑ j, g j) + _
  rw [Fintype.sum_option,← sum_erase_add _ (fun j => f (some j)) (mem_univ i),
    ← sum_erase_add _ g (mem_univ i),he]
  simp [f,g,row_eq,signAt,budget,old]
  ring

theorem full_rows (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (i : ι) (h : Fin r → ℝ) (s : ℝ) : Function.Injective (rows A i h s).mulVec := by
  intro x y he
  by_contra hn
  have hz : rows A i h s *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
  have hc : cost (rows A i h s) (budget w i) (x-y) = 0 := by simp [cost,hz]
  rw [cost_rows] at hc
  exact (add_pos_of_pos_of_nonneg (cost_pos ha hw (sub_ne_zero.mpr hn))
    (mul_nonneg (mul_nonneg (hw i).le (sq_nonneg _)) (sq_nonneg _))).ne' hc

theorem gap_cont (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (i : ι) (h : Fin r → ℝ) (S : Finset (Option ι)) (x : Fin r → ℝ) :
    Continuous fun s : ℝ => gap (rows A i h s) (budget w i) S x := by
  simp only [gap,cost_rows,row_eq]
  fun_prop

end RA18.Weight.Split
