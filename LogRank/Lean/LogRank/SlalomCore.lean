module

public import LogRank.LensLeft

/-! One contraction with paired and independent input bounds. -/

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

/-- The same map is used on matching labels and independent labels. -/
def Acts (v : X → H → ℝ) (w : X → L → ℝ) (ε ρ : ℝ) : Prop :=
  ∃ S : Matrix (H × L) (H × L) ℝ, Contractive S ∧
    (∑ i, en (pair (v i) (w i) - S *ᵥ pair (v i) (w i))) ≤
        (Fintype.card X : ℝ) * ε ∧
    (∑ i, ∑ j, en (S *ᵥ pair (v i) (w j))) ≤
        (Fintype.card X : ℝ)^2 * ρ

/-- The linear map on the right register after fixing the incoming left vector. -/
def sectionOf (S : Matrix (H × L) (H × L) ℝ) (y : H → ℝ) : Matrix (H × L) L ℝ :=
  Matrix.of fun z j => ∑ h, S z (h,j) * y h

theorem section_apply (S : Matrix (H × L) (H × L) ℝ) (y : H → ℝ) (x : L → ℝ) :
    sectionOf S y *ᵥ x = S *ᵥ pair y x := by
  funext z
  simp only [sectionOf, Matrix.of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    pair, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

/-- Move the input letter to the output, retaining the complete right covariance. -/
def bank (S : Matrix (H × L) (H × L) ℝ) (P : Matrix L L ℝ) :
    Matrix ((H × L) × L) H ℝ :=
  Matrix.of fun z h => ∑ i, S z.1 (h,i) * P i z.2

theorem bank_apply (S : Matrix (H × L) (H × L) ℝ) (P : Matrix L L ℝ) (y : H → ℝ) :
    bank S P *ᵥ y = flat (sectionOf S y * P) := by
  funext z
  simp only [mulVec, dotProduct, bank, flat, Matrix.of_apply, sectionOf, Matrix.mul_apply,
    Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem bank_energy (S : Matrix (H × L) (H × L) ℝ) (P : Matrix L L ℝ) (y : H → ℝ) :
    en (bank S P *ᵥ y) = Angle.mass (sectionOf S y * P) := by
  rw [bank_apply]
  exact flat_mass _

/-- Charge one more right letter without paying for a second left register. -/
def Toll (T : Matrix (H × L) (H × L) ℝ) (β : ℝ) : Prop :=
  ∀ y : H → ℝ, Angle.mass (sectionOf T y) ≤ β * en y

end LogRank.Slalom
