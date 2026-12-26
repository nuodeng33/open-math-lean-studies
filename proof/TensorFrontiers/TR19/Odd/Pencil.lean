module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Norm bounds for a real matrix pencil

When the square slices have odd size, some unit combination of them is singular.
Projecting each standard basis vector away from a unit kernel vector saves one
full copy of the squared operator bound in the sum of squared row norms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Pencil

open scoped Matrix

variable {p q : ℕ}

/-- Squared Euclidean norm. -/
def vecSq (x : Fin p → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Sum of squared row norms. -/
def matSq (A : Matrix (Fin p) (Fin q) ℝ) : ℝ := ∑ i, vecSq (A i)

/-- A uniform squared norm bound for the linear map on row vectors. -/
def Bound (A : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) : Prop :=
  ∀ x : Fin p → ℝ, vecSq (x ᵥ* A) ≤ c * vecSq x

theorem dot_self (x : Fin p → ℝ) : x ⬝ᵥ x = vecSq x := by
  simp [dotProduct, vecSq, sq]

theorem vecSq_smul (r : ℝ) (x : Fin p → ℝ) : vecSq (r • x) = r ^ 2 * vecSq x := by
  simp [vecSq, mul_pow, Finset.mul_sum]

private theorem factor (x : Fin p → ℝ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (v : Fin p → ℝ), 0 < r ∧ vecSq v = 1 ∧ x = r • v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h : 0 < vecSq x :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hr := Real.sqrt_pos.mpr h
  refine ⟨Real.sqrt (vecSq x), (Real.sqrt (vecSq x))⁻¹ • x, hr, ?_, ?_⟩
  · rw [vecSq_smul, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private theorem vecSq_le {c : ℝ} (hc : 0 ≤ c) (x : Fin q → ℝ)
    (h : ∀ y, vecSq y = 1 → (x ⬝ᵥ y) ^ 2 ≤ c) : vecSq x ≤ c := by
  by_cases hx : x = 0
  · simpa [hx, vecSq] using hc
  obtain ⟨r,v,_,hv,rfl⟩ := factor x hx
  simpa [smul_dotProduct, dot_self, hv, vecSq_smul] using h v hv

/-- A bound for all unit-vector pairings implies an operator bound. -/
theorem bound_of_dot (A : Matrix (Fin p) (Fin q) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, vecSq x = 1 → vecSq y = 1 → ((x ᵥ* A) ⬝ᵥ y) ^ 2 ≤ c) : Bound A c := by
  intro x
  by_cases hx : x = 0
  · simp [hx, vecSq]
  obtain ⟨r,v,_,hv,rfl⟩ := factor x hx
  rw [Matrix.smul_vecMul, vecSq_smul, vecSq_smul, hv, mul_one, mul_comm c]
  exact mul_le_mul_of_nonneg_left (vecSq_le hc _ (fun y hy => h v y hv hy)) (sq_nonneg _)

theorem matSq_le {A : Matrix (Fin p) (Fin q) ℝ} {c : ℝ} (h : Bound A c) :
    matSq A ≤ p * c := by
  have hrow (i : Fin p) : vecSq (A i) ≤ c := by
    have hi := h (Pi.single i 1)
    rw [Matrix.single_one_vecMul, ← dot_self (Pi.single i (1 : ℝ)), single_one_dotProduct] at hi
    simpa [Matrix.row] using hi
  calc
    matSq A ≤ ∑ _ : Fin p, c := Finset.sum_le_sum fun i _ => hrow i
    _ = p * c := by simp

private theorem projected (u : Fin p → ℝ) (hu : vecSq u = 1) (i : Fin p) :
    vecSq (Pi.single i 1 - u i • u) = 1 - u i ^ 2 := by
  rw [← dot_self, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dot_self u, hu,
    dotProduct_single_one, single_one_dotProduct, dotProduct_single_one]
  simp
  ring

/-- Projecting away from a left null vector saves one copy of `c`. -/
theorem matSq_le_of_singular {A : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} (h : Bound A c)
    (hdet : A.det = 0) : matSq A ≤ (p - 1 : ℝ) * c := by
  obtain ⟨x,hx,hnull⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨r,u,hr,hu,rfl⟩ := factor x hx
  rw [Matrix.smul_vecMul, smul_eq_zero] at hnull
  have hker := hnull.resolve_left hr.ne'
  have hrow (i : Fin p) : vecSq (A i) ≤ c * (1 - u i ^ 2) := by
    have hi := h (Pi.single i 1 - u i • u)
    rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.smul_vecMul, hker,
      smul_zero, sub_zero, projected u hu i] at hi
    exact hi
  calc
    matSq A ≤ ∑ i, c * (1 - u i ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = (p - 1 : ℝ) * c := by
      unfold vecSq at hu
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu, mul_comm]
      simp

/-- A unit combination of two real square matrices of odd size is singular. -/
theorem singular_combination (hp : Odd p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ (a • A + b • B).det = 0 := by
  let f : ℝ → ℝ := fun t => (Real.cos t • A + Real.sin t • B).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    fun_prop
  have hop : f Real.pi = -f 0 := by
    simp [f, Matrix.det_neg, hp.neg_one_pow]
  obtain ⟨t, ht⟩ : ∃ t, f t = 0 := by
    rcases le_total (f 0) 0 with h | h
    · exact intermediate_value_univ 0 Real.pi hc ⟨h, by rw [hop]; exact neg_nonneg.mpr h⟩
    · exact intermediate_value_univ Real.pi 0 hc ⟨by rw [hop]; exact neg_nonpos.mpr h, h⟩
  exact ⟨Real.cos t, Real.sin t, Real.cos_sq_add_sin_sq _, ht⟩

theorem rotate (A B : Matrix (Fin p) (Fin q) ℝ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    matSq (a • A + b • B) + matSq ((-b) • A + a • B) = matSq A + matSq B := by
  unfold matSq vecSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (a ^ 2 + b ^ 2) * (A i j ^ 2 + B i j ^ 2) := by ring
    _ = _ := by rw [hab, one_mul]

/-- The total squared Frobenius norm attainable by a pencil with unit operator bound. -/
def capacity (p q : ℕ) : ℝ := if p = q ∧ Odd p then 2 * p - 1 else 2 * p

theorem capacity_bound (A B : Matrix (Fin p) (Fin q) ℝ) {c : ℝ}
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → Bound (a • A + b • B) c) :
    matSq A + matSq B ≤ capacity p q * c := by
  unfold capacity
  split
  · rename_i he
    obtain ⟨rfl, hp⟩ := he
    obtain ⟨a,b,hab,hs⟩ := singular_combination hp A B
    have h1 := matSq_le_of_singular (h a b hab) hs
    have h2 := matSq_le (h (-b) a (by rw [neg_sq, add_comm, hab]))
    rw [← rotate A B hab]
    linarith
  · have ha : Bound A c := by simpa using h 1 0 (by norm_num)
    have hb : Bound B c := by simpa using h 0 1 (by norm_num)
    linarith [matSq_le ha, matSq_le hb]

end TensorFrontiers.TR19.Pencil
