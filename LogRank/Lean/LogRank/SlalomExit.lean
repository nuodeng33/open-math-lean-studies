module

public import LogRank.SlalomLoss

/-! Use the initial and final left labels as coefficients, leaving a right-only sketch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

def exitMap (R : Matrix (H × L) (H × L) ℝ) : Matrix L (H × H × L) ℝ :=
  Matrix.of fun l a => R (a.1,l) a.2

theorem exit_mass (R : Matrix (H × L) (H × L) ℝ) :
    Angle.mass (exitMap R) = Angle.mass R := by
  simp only [Angle.mass_sum, Fintype.sum_prod_type, exitMap, Matrix.of_apply]
  rw [sum_comm]

theorem exit_apply (R : Matrix (H × L) (H × L) ℝ)
    (y : H → ℝ) (v : H × L → ℝ) (l : L) :
    (exitMap R *ᵥ pair y v) l = ∑ i, y i * (R *ᵥ v) (i,l) := by
  simp only [exitMap, Matrix.of_apply, mulVec, dotProduct, pair, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem exit_loss (R : Matrix (H × L) (H × L) ℝ) {y : H → ℝ} (x : L → ℝ) (hy : en y = 1) :
    en (x - exitMap R *ᵥ pair y (pair y x)) ≤ en (pair y x - R *ᵥ pair y x) := by
  rw [en_sum, en_sum, Fintype.sum_prod_type_right]
  apply sum_le_sum
  intro l _
  let u : H → ℝ := fun i => (pair y x - R *ᵥ pair y x) (i,l)
  have h₁ : y ⬝ᵥ u = (x - exitMap R *ᵥ pair y (pair y x)) l := by
    rw [Pi.sub_apply, exit_apply, dotProduct]
    simp only [u, Pi.sub_apply, pair, mul_sub, sum_sub_distrib]
    congr 1
    conv_rhs => rw [← one_mul (x l), ← hy]
    simp only [en, dotProduct, Finset.sum_mul, mul_assoc]
  have hh := Angle.cs y u
  rw [h₁, show y ⬝ᵥ y = 1 from hy, one_mul] at hh
  exact hh.trans_eq (en_sum u)

theorem recover (ht : Contractive T) (J : Matrix H H ℝ)
    {y : H → ℝ} {x : L → ℝ} (hy : en y = 1) (hx : en x = 1) (k : ℕ) :
    en (mono x k - exitMap (run T J k) *ᵥ pair y (pair y (mono x k))) ≤
      2^k * (en (y-J *ᵥ y) + 2 * en (pair y x - T *ᵥ pair y x)) :=
  (exit_loss _ _ hy).trans (read_loss ht hx y J k)

end LogRank.Slalom
