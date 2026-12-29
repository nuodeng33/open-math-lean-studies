module

public import LogRank.BlockLimitEquality

/-! Bound the frame of all ordered differences and compute its total energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : Fin n → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

variable {B : Fin n → I → ℝ}

theorem frame (ha : Labels (equal n) a B h) (hn : 0 < n) :
    Upper (fun w : Fin n × Fin n => a w.1-a w.2) 16 := by
  intro v
  let g (i : Fin n) := v ⬝ᵥ B i
  have hu : ∑ i, (g i)^2 ≤ (n:ℝ)*(v ⬝ᵥ v) := by
    simpa only [Fintype.card_fin] using ha.second v
  have hm (i j : Fin n) :
      (n:ℝ)^2 * (v ⬝ᵥ (a i-a j))^2 ≤ 8*((g i)^2+(g j)^2) := by
    rw [← mul_pow,diff ha]
    change (2*(g j - g i))^2 ≤ _
    nlinarith only [sq_nonneg (g i + g j)]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  rw [Fintype.sum_prod_type,mul_sum]
  apply le_trans (b := ∑ i, ∑ j, 8*((g i)^2+(g j)^2))
  · exact sum_le_sum fun i _ => by rw [mul_sum]; exact sum_le_sum fun j _ => hm i j
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

theorem energy (ha : Labels (equal n) a B h) (hn : 0 < n) :
    ∑ p : Fin n × Fin n, (a p.1-a p.2) ⬝ᵥ (a p.1-a p.2) = 8*((n:ℝ)-1) := by
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  have he (i j : Fin n) : (n:ℝ)*((a i-a j) ⬝ᵥ (a i-a j)) =
      8 - (if i = j then 8 else 0) := by
    by_cases h : i = j
    · simp [h]
    rw [ite_eq_right h,sub_zero,equidistant ha i j h]
  simp only [Fintype.sum_prod_type,mul_sum,he,sum_sub_distrib]
  simp
  ring

end LogRank.BlockLimit
