module

public import LogRank.SwapDualIff

/-! Apply the same trace-norm test to every label component at no extra cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J]

variable [Fintype Z] {U : Matrix I Z ℝ}

/-- Put the same polar test on every label component. -/
def repeatOn (J : Type) (U : Matrix I Z ℝ) : Matrix (I × J) (Z × J) ℝ :=
  Matrix.of fun p q => if p.2 = q.2 then U p.1 q.1 else 0

def stripAt (A : Matrix V (I × J) ℝ) (j : J) : Matrix V I ℝ :=
  Matrix.of fun l i => A l (i,j)

omit [Fintype Z] in
theorem strip_mul (A : Matrix V (I × J) ℝ) (U : Matrix I Z ℝ) (j : J) :
    stripAt (A * repeatOn J U) j = stripAt A j * U := by
  ext l z
  simp [stripAt,repeatOn,Matrix.mul_apply,Fintype.sum_prod_type]

theorem strip_mass [Fintype V] (A : Matrix V (I × J) ℝ) :
    mass A = ∑ j, mass (stripAt A j) := by
  simp only [mass_sum,Fintype.sum_prod_type,stripAt,of_apply]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem polar_repeat (hU : PolarTest U) : PolarTest (repeatOn J U) := by
  intro V _ A
  rw [strip_mass,strip_mass A]
  exact sum_le_sum fun j _ => by rw [strip_mul]; exact hU _

theorem nuc_mul (hU : PolarTest U) (A : Matrix J I ℝ) :
    nuclear (A * U) ≤ nuclear A := by
  obtain ⟨_,_,B,C,h,hb,hc⟩ := nuclear_factors A
  have ha := nuclear_charge B (C*U)
  rw [← Matrix.mul_assoc,← h,hb] at ha
  apply le_of_sq_le_sq _ (nuclear_nn _)
  rw [sq (nuclear A)]
  exact ha.trans (mul_le_mul_of_nonneg_left ((hU C).trans hc) (nuclear_nn _))

end LogRank.SwapDual
