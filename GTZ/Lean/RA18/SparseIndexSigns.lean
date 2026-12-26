module

public import RA18.SparseIndexMode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Independent sign changes on the two labels of an exchange. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {g : ℝ}

def orient (x : ι → ℝ) (i : ι) : ℝ := if x i < 0 then -1 else 1

def reflect (a x : ι → ℝ) : ι → ℝ := fun i => a i * x i

def signs (a : ι → ℝ) (b : κ → ℝ) (T : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => a i * T i j * b j

omit [Fintype ι] in
theorem orient_sq (x : ι → ℝ) (i) : (orient x i)^2 = 1 := by
  unfold orient
  split <;> norm_num

omit [Fintype ι] in
theorem orient_nn (x : ι → ℝ) (i) : 0 ≤ reflect (orient x) x i := by
  unfold reflect orient
  split
  · rw [neg_one_mul];exact neg_nonneg.mpr (by linarith)
  rw [one_mul];exact le_of_not_gt (by assumption)

omit [Fintype ι] in
theorem reflect_twice {a : ι → ℝ} (ha : ∀ i, (a i)^2=1) (x : ι → ℝ) :
    reflect a (reflect a x) = x := by
  funext i
  unfold reflect
  rw [← mul_assoc,← pow_two,ha,one_mul]

theorem reflect_sq {a : ι → ℝ} (ha : ∀ i, (a i)^2=1) (x : ι → ℝ) :
    sq (reflect a x) = sq x := by
  simp [sq,reflect,mul_pow,ha]

omit [Fintype ι] in
theorem reflect_zero {a : ι → ℝ} (ha : ∀ i, (a i)^2=1) {x : ι → ℝ}
    (hx : x ≠ 0) : reflect a x ≠ 0 := by
  intro hh
  apply hx
  rw [← reflect_twice ha x,hh]
  funext i
  exact mul_zero _

omit [Fintype ι] in
theorem signs_apply (a : ι → ℝ) (b : κ → ℝ) (T : Matrix ι κ ℝ) (y : κ → ℝ) :
    signs a b T *ᵥ y = reflect a (T *ᵥ reflect b y) := by
  funext i
  simp only [signs,mulVec,dotProduct,of_apply,reflect,mul_sum,mul_assoc]

omit [Fintype ι] [Fintype κ] in
theorem signs_transpose (a : ι → ℝ) (b : κ → ℝ) (T : Matrix ι κ ℝ) :
    (signs a b T)ᵀ = signs b a Tᵀ := by
  ext i j
  simp only [signs,transpose_apply,of_apply]
  ring

theorem Mode.signs {a : ι → ℝ} {b : κ → ℝ} (h : Mode T g u v)
    (ha : ∀ i, (a i)^2=1) (hb : ∀ j, (b j)^2=1) :
    Mode (Index.signs a b T) g (reflect a u) (reflect b v) := by
  refine ⟨h.large,(reflect_sq ha _).trans h.left,(reflect_sq hb _).trans h.right,
    ?_,?_,fun x hx => ?_⟩
  · rw [signs_apply,reflect_twice hb,h.forward]
    funext i
    simp only [reflect,Pi.smul_apply,smul_eq_mul];ring
  · rw [signs_transpose,signs_apply,reflect_twice ha,h.back]
    funext i
    simp only [reflect,Pi.smul_apply,smul_eq_mul];ring
  have he : u ⬝ᵥ reflect a x = 0 := by
    refine Eq.trans ?_ hx
    exact sum_congr rfl fun i _ => by unfold reflect;ring
  rw [signs_transpose,signs_apply,reflect_sq hb]
  exact (h.small _ he).trans_eq (reflect_sq ha x)

end RA18.Weight.Index
