module

public import LogRank.FrontierScale

/-! At large rank one coarse level gives a fixed proportional decrease with low index cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem coarse_fit (hk : 16 ≤ k) (hj : 16*j ≤ 15*k)
    (hh : lost n a ≤ lost n k + 1) (hs : lost n k ≤ 4*width n) :
    Fits n k j (8*(lost n a+5)) := by
  have he := linear_gain (show 0 < k by omega) (show j ≤ k by omega)
  have h₁ : 16*((max 1 j : ℕ):ℝ) ≤ 15*k := by
    exact_mod_cast (show 16*max 1 j ≤ 15*k by omega)
  have hl : (1:ℝ)/16 ≤ ell k - ell j := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k)
    linarith only [he,h₁]
  have hw := width_lb n
  have h₂ : 32*(8*(lost n a+5)+3*width n) ≤ slope n k := by unfold slope;omega
  unfold Fits
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (slope n k)))
  have h₃ : (32:ℝ)*(8*(lost n a+5)+3*width n) ≤ slope n k := by exact_mod_cast h₂
  push_cast
  linarith

theorem coarse_pay (hk : base n ≤ k) (hs : lost n k ≤ 4*width n)
    (h₁ : 7*k ≤ 8*t) (h₂ : 4*t ≤ 7*k) (ha : t ≤ a) (hj : 4*j ≤ 2*k+t) :
    Pay n k a j := by
  have hx : 1024*(n+1) ≤ k := by
    unfold base at hk
    rw [pow_two,← mul_assoc] at hk
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans hk
  have hd := shift_loss (n := n) (h := 1) (a := a) (k := k) (by norm_num;omega)
  have hp := coarse_fit (by omega : 16 ≤ k) (by omega : 16*j ≤ 15*k) hd hs
  refine ⟨by omega,by omega,by omega,_,by unfold cap lost;omega,?_,hp⟩
  calc
    _ ≤ (lost n a+5)*(8*(a-j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end LogRank.Frontier
