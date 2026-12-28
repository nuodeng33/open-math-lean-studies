module

public import LogRank.JetRankPower

/-! Both singular directions are exact images under two reshapes of the same test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Compression
variable {H L K : Type}

def leftShape (Q : Matrix K (H × L) ℝ) : Matrix H (L × K) ℝ :=
  Matrix.of fun a u => Q u.2 (a,u.1)

def rightShape (Q : Matrix K (H × L) ℝ) : Matrix L (H × K) ℝ :=
  Matrix.of fun b u => Q u.2 (u.1,b)

variable [Fintype K] {Q : Matrix K (H × L) ℝ} {M : Matrix H L ℝ} {c : K → ℝ}

theorem leftShape_read [Fintype L] (he : flat M = Qᵀ *ᵥ c) (w : L → ℝ) :
    leftShape Q *ᵥ pair w c = M *ᵥ w := by
  funext a
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,leftShape,of_apply,pair]
  refine sum_congr rfl fun b _ => ?_
  have hh : M a b = ∑ k, Q k (a,b) * c k := congrFun he (a,b)
  rw [hh,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem rightShape_read [Fintype H] (he : flat M = Qᵀ *ᵥ c) (v : H → ℝ) :
    rightShape Q *ᵥ pair v c = Mᵀ *ᵥ v := by
  funext b
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,rightShape,of_apply,pair,transpose_apply]
  refine sum_congr rfl fun a _ => ?_
  have hh : M a b = ∑ k, Q k (a,b) * c k := congrFun he (a,b)
  rw [hh,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable [Fintype H] [Fintype L]

theorem leftShape_mass (Q : Matrix K (H × L) ℝ) :
    Angle.mass (leftShape Q) = Angle.mass Q := by
  rw [← Angle.mass_trans Q]
  simp only [Angle.mass_sum,Fintype.sum_prod_type,leftShape,of_apply,transpose_apply]

theorem rightShape_mass (Q : Matrix K (H × L) ℝ) :
    Angle.mass (rightShape Q) = Angle.mass Q := by
  rw [← Angle.mass_trans Q]
  simp only [Angle.mass_sum,Fintype.sum_prod_type,rightShape,of_apply,transpose_apply]
  rw [sum_comm]

def jointShape (Q : Matrix K (H × L) ℝ) (g : ℕ) :
    Matrix (Slots H L g) (Slots (L × K) (H × K) g) ℝ :=
  kronecker (matrixPower (leftShape Q) g) (matrixPower (rightShape Q) g)

theorem jointShape_mass (Q : Matrix K (H × L) ℝ) (g : ℕ) :
    Angle.mass (jointShape Q g) = (Angle.mass Q ^ 2)^g := by
  rw [jointShape,mass_kron,matrixPower_mass,matrixPower_mass,leftShape_mass,
    rightShape_mass,← mul_pow,sq]

end LogRank.Jet
