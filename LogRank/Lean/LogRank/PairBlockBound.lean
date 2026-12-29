module

public import LogRank.PairBlockMatrix

/-! Cancel the input cardinalities in the interpolation inequality. Both spectral scales remain explicit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBlock

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

variable {F : X → Y → ℝ} {r : X → Matrix Y I ℝ} {l : Y → Matrix X J ℝ}

theorem fourth_nn (F : X → Y → ℝ) (r : X → Matrix Y I ℝ) (l : Y → Matrix X J ℝ) :
    0 ≤ fourth F r l := nn_of fun _ => nn_of fun _ => mass_nn _

theorem energy_nn (F : X → Y → ℝ) (r : X → Matrix Y I ℝ) (l : Y → Matrix X J ℝ) :
    0 ≤ energy F r l := nn_of fun _ => nn_of fun _ =>
  mul_nonneg (mul_nonneg (sq_nonneg _) (nn _)) (nn _)

theorem bound [Nonempty X] [Nonempty Y] (A : Matrix (X × I) Z ℝ) (B : Matrix (Y × J) Z ℝ)
    (he : table F r l = A*Bᵀ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a*mass A ≤ Fintype.card X * c) (hB : b*mass B ≤ Fintype.card Y * t) :
    a*b*(energy F r l)^3 ≤ c*t*fourth F r l := by
  have hv := factored A B he
  rw [second_eq,fourth_eq] at hv
  have hp := mul_le_mul hA hB (mul_nonneg hb (mass_nn _)) ((mul_nonneg ha (mass_nn _)).trans hA)
  have hq := fourth_nn F r l
  let d := Fintype.card X * (Fintype.card Y:ℝ)
  have hd : 0 < d := by
    have hx := Fintype.card_pos (α := X)
    have hy := Fintype.card_pos (α := Y)
    unfold d
    positivity
  apply le_of_mul_le_mul_left _ (pow_pos hd 3)
  unfold d
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right hp (mul_nonneg (sq_nonneg (Fintype.card X *
      (Fintype.card Y:ℝ))) hq)]

theorem cardinal [Nonempty X] (A : X → Matrix Y Z ℝ) :
    mass (Matrix.of fun i : X × Y => A i.1 i.2) =
      Fintype.card X * mean (fun x => mass (A x)) := by
  simp only [mass_sum,Fintype.sum_prod_type,of_apply,← sum_eq]

end LogRank.PairBlock
