module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity

/-!
RA-18 over the real numbers. The inverse is taken only after a nonzero
determinant check. The norm on a square matrix is the Euclidean operator norm.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RA18
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {n r : ℕ}

abbrev Frame (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ
abbrev Choice (n r : ℕ) := {I : Finset (Fin n) // I.card = r}

/-- Each row of the chosen square submatrix comes from a different index in I. -/
def order (I : Choice n r) : Fin r ≃ I.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe I.val).trans I.property)).symm

def block (A : Frame n r) (I : Choice n r) : Frame r r :=
  A.submatrix (fun k => (order I k).val) id

def Valid (A : Frame n r) (I : Choice n r) : Prop :=
  (block A I).det ≠ 0 ∧ ‖(block A I)⁻¹‖ ≤ Real.sqrt n

def Claim (n r : ℕ) : Prop :=
  ∀ A : Frame n r, Aᵀ * A = 1 → ∃ I : Choice n r, Valid A I

def Original : Prop := ∀ n r : ℕ, 1 ≤ r → r < n → Claim n r

def sq {α : Type*} [Fintype α] (x : α → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sq_dot {α : Type*} [Fintype α] (x : α → ℝ) : sq x = x ⬝ᵥ x := by
  simp only [sq,dotProduct,pow_two]

theorem sq_nonnegative {α : Type*} [Fintype α] (x : α → ℝ) : 0 ≤ sq x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sq_zero_iff {α : Type*} [Fintype α] (x : α → ℝ) : sq x = 0 ↔ x = 0 := by
  rw [sq_dot, dotProduct_self_eq_zero]

theorem norm_coord {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (sq x) := by
  rw [EuclideanSpace.norm_eq]
  simp [sq,Real.norm_eq_abs]

theorem op_bound_iff (A : Frame r r) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ Real.sqrt c ↔ ∀ x, sq (A *ᵥ x) ≤ c * sq x := by
  have equiv (x : Fin r → ℝ) :
      ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ Real.sqrt c * ‖WithLp.toLp 2 x‖ ↔
      sq (A *ᵥ x) ≤ c * sq x := by
    rw [norm_coord,norm_coord,← Real.sqrt_mul hc,
      Real.sqrt_le_sqrt_iff (mul_nonneg hc (sq_nonnegative _))]
  constructor
  · intro h x
    exact (equiv x).mp ((A.l2_opNorm_mulVec x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  intro h
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x =>
    (equiv x.ofLp).mpr (h x.ofLp)

theorem inverse_iff (B : Frame r r) {c : ℝ} (hc : 0 ≤ c) :
    B.det ≠ 0 ∧ ‖B⁻¹‖ ≤ Real.sqrt c ↔ ∀ x, sq x ≤ c * sq (B *ᵥ x) := by
  rw [op_bound_iff B⁻¹ hc]
  constructor
  · rintro ⟨hdet, h⟩ x
    simpa only [mulVec_mulVec,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
      using h (B *ᵥ x)
  intro h
  have hd : B.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hv' := h v
    rw [he,(sq_zero_iff _).mpr rfl,mul_zero] at hv'
    exact hv ((sq_zero_iff v).mp (le_antisymm hv' (sq_nonnegative v)))
  refine ⟨hd,fun x => ?_⟩
  simpa only [mulVec_mulVec,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using h (B⁻¹ *ᵥ x)

theorem isometry_sq {A : Frame n r} (hA : Aᵀ * A = 1) (x : Fin r → ℝ) :
    sq (A *ᵥ x) = sq x := by
  rw [sq_dot,sq_dot,← vecMul_transpose,← dotProduct_mulVec]
  rw [vecMul_transpose, mulVec_mulVec, hA, one_mulVec]

theorem block_sq (A : Frame n r) (I : Choice n r) (x : Fin r → ℝ) :
    sq (block A I *ᵥ x) = ∑ i ∈ I.val, (A *ᵥ x) i ^ 2 := by
  calc
    _ = ∑ i : I.val, (A *ᵥ x) i.val ^ 2 :=
      Fintype.sum_equiv (order I) _ _ fun _ => rfl
    _ = _ := Finset.sum_attach I.val (fun i => (A *ᵥ x) i ^ 2)

theorem valid_iff (A : Frame n r) (I : Choice n r) :
    Valid A I ↔ ∀ x : Fin r → ℝ, sq x ≤ n * ∑ i ∈ I.val, (A *ᵥ x) i ^ 2 := by
  rw [Valid,inverse_iff _ (Nat.cast_nonneg n)]
  simp only [block_sq]

end RA18
