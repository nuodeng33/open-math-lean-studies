module

public import TensorFrontiers.TR19.Hurwitz.Isometry

/-! The trace test for a nonnegative quadratic form saturated in one direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

abbrev V (m : ℕ) := Fin m → ℝ

def basis (i : Fin a) : V a := Pi.single i 1

@[simp] theorem vs_basis (i : Fin a) : vecSq (basis i) = 1 := sq_single i
@[simp] theorem dot_basis (v : V a) (i : Fin a) : v ⬝ᵥ basis i = v i := by
  simp [basis]
@[simp] theorem basis_dot (v : V a) (i : Fin a) : basis i ⬝ᵥ v = v i := by
  simp [basis]

theorem vs_nonneg (x : V a) : 0 ≤ vecSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vs_add (x y : V a) :
    vecSq (x + y) = vecSq x + vecSq y + 2 * (x ⬝ᵥ y) := by
  rw [← dot_self, add_dotProduct, dotProduct_add, dotProduct_add, dot_self, dot_self,
    dotProduct_comm y x]
  ring

theorem vs_lin (x y : V a) (s : ℝ) :
    vecSq (x + s • y) = vecSq x + 2 * s * (x ⬝ᵥ y) + s^2 * vecSq y := by
  rw [vs_add, vecSq_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem vs_zero {x : V a} (h : vecSq x = 0) : x = 0 := by
  ext i
  apply sq_eq_zero_iff.mp
  exact le_antisymm ((Finset.single_le_sum (f := fun i => (x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h) (sq_nonneg _)

theorem vs_pos {x : V a} (h : x ≠ 0) : 0 < vecSq x :=
  lt_of_le_of_ne (vs_nonneg _) fun e => h (vs_zero e.symm)

theorem unit_scale (x : V a) (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : V a), 0 < r ∧ vecSq u = 1 ∧ x = r • u := by
  let r := Real.sqrt (vecSq x)
  have hp : 0 < r := Real.sqrt_pos.mpr (vs_pos hx)
  have hr : r^2 = vecSq x := Real.sq_sqrt (vs_nonneg x)
  refine ⟨r, r⁻¹ • x, hp, ?_, ?_⟩
  · rw [vecSq_smul, inv_pow, hr, inv_mul_cancel₀ (vs_pos hx).ne']
  · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- A quadratic identity along every affine line. -/
def Quadratic (f : V a → ℝ) : Prop :=
  ∀ x y (t : ℝ), f (x + t • y) =
    f x + t * (f (x+y) - f x - f y) + t^2 * f y

namespace Quadratic

variable {f g : V a → ℝ}

theorem sub (hf : Quadratic f) (hg : Quadratic g) : Quadratic (fun x => f x - g x) := by
  intro x y t
  dsimp only
  rw [hf x y t, hg x y t]
  ring

theorem mul (hf : Quadratic f) (r : ℝ) : Quadratic (fun x => r * f x) := by
  intro x y t
  dsimp only
  rw [hf x y t]
  ring

theorem sum {ι : Type} [Fintype ι] {s : ι → V a → ℝ}
    (h : ∀ i, Quadratic (s i)) : Quadratic (fun x => ∑ i, s i x) := by
  intro x y t
  simp only [fun i => h i x y t, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

theorem vs : Quadratic (fun x : V a => vecSq x) := by
  intro x y t
  dsimp only
  rw [vs_lin, vs_add]
  ring

theorem sq (l : V a → ℝ)
    (h : ∀ x y (t : ℝ), l (x + t • y) = l x + t * l y) :
    Quadratic (fun x => (l x)^2) := by
  intro x y t
  dsimp only
  have he : l (x+y) = l x + l y := by simpa using h x y 1
  rw [h, he]
  ring

theorem dot (z : V a) : Quadratic (fun x => (z ⬝ᵥ x)^2) :=
  sq _ fun x y t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem para (h : Quadratic f) (x y : V a) :
    f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
  have he := h x y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at he
  linarith

end Quadratic

end Reduction

end TensorFrontiers.TR19
