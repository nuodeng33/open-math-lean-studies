module

public import LogRank.SpectrumCredit

/-! Extract a rectangle with an error rate close to that of the two scores. The rank cap is that of the true table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

open LogRank.Positive

variable [Fintype X] [Fintype Y] {P : Bool → X → Y → ℝ}

theorem validate (hp : ∀ w, Cost (P w) ((2:ℝ)^k))
    (hs : (Fintype.card X:ℝ)*Fintype.card Y ≤ scores f s b P) :
    ∃ (U : Finset X) (V : Finset Y) (w : Bool),
      Fintype.card X*Fintype.card Y ≤ 2^(k+1+height b)*(U.card*V.card) ∧
      s*misses f U V w ≤ (b+1)*(U.card*V.card) := by
  let Z (w : Bool) := box (P w * weight f s b w) univ univ
  have he : ∃ w, (Fintype.card X:ℝ)*Fintype.card Y ≤ 2*Z w := by
    change _ ≤ Z true + Z false at hs
    rcases le_total (Z true) (Z false) with h | h
    · exact ⟨false,by linarith⟩
    exact ⟨true,by linarith⟩
  obtain ⟨w,hw⟩ := he
  obtain ⟨U,V,ht⟩ := (hp w).extract (weight f s b w)
  have h := hw.trans (mul_le_mul_of_nonneg_left ht zero_le_two)
  rw [weight_sum,← mul_assoc,← pow_succ'] at h
  have hz := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (Fintype.card X:ℝ)*
    Fintype.card Y).trans h) (by positivity : (0:ℝ) < 2^(k+1))
  refine ⟨U,V,w,?_,by exact_mod_cast sub_nonneg.mp hz⟩
  have hh : ((b:ℝ)+1) ≤ 2^height b := by exact_mod_cast lt_two_height b
  have hu := (sub_le_self (((b:ℝ)+1)*(U.card*V.card)) (show (0:ℝ) ≤ s*misses f U V w by positivity)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  have hv := h.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_assoc,← pow_add] at hv
  exact_mod_cast hv

end LogRank.Spectrum
