module

public import LogRank.AbundantScores

/-! A new low-depth protocol on arbitrarily edited inputs cannot overcome the original rectangle penalty. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

open Spectrum

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Even.score (hh : Even f h t) {P : Bool → X → Y → ℝ}
    (hp : ∀ w, Cost (P w) ((2:ℝ)^k)) (hk : k+1+a ≤ h) :
    (2:ℝ)^a*scores f t 0 P < (Fintype.card X:ℝ)*Fintype.card Y := by
  let A := (Fintype.card X:ℝ)*Fintype.card Y
  let Z (w : Bool) := box (P w * weight f t 0 w) univ univ
  have he (w : Bool) : (2:ℝ)^h*Z w < 2^k*A := by
    obtain ⟨U,V,hx⟩ := (hp w).extract (weight f t 0 w)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^h))
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (hh.rect w U V) (by positivity)
  have hx : (2:ℝ)^h*scores f t 0 P < 2^(k+1)*A := by
    rw [scores,mul_add,pow_succ',mul_assoc,two_mul]
    exact add_lt_add (he true) (he false)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^h)
  rw [mul_left_comm]
  apply (mul_lt_mul_of_pos_left hx (by positivity : 0 < (2:ℝ)^a)).trans_le
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (by unfold A; positivity)

theorem Even.interactive (hh : Even f h t) (g : X → Y → Bool)
    (hk : detCommComplexity g+1+a ≤ h) :
    2^a*(Fintype.card X*Fintype.card Y) <
      Fintype.card X*Fintype.card Y + 2^a*(t*changes f g) := by
  obtain ⟨P,hg,hP⟩ := computes_min g
  have hp (w : Bool) : Cost (Signal.yes g w) ((2:ℝ)^detCommComplexity g) := by
    rw [← hg] at hP ⊢
    exact (Signal.leaf_cost P w).mono (pow_le_pow_right₀ (by norm_num) hP)
  have he := hh.score hp hk
  rw [credit,Nat.cast_zero,zero_add,one_mul,mul_sub,sub_lt_iff_lt_add] at he
  exact_mod_cast he

end LogRank.Abundant
