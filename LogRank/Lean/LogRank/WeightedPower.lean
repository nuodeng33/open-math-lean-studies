module

public import LogRank.HilbertScale

/-! Translate a mixed-generation estimate into a bound on the
actual power chosen by the protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CorrectionPower

open Weighted ProductGrowth Correlation
variable {X Y : Type} [Fintype X] {b l : ℕ} {V P E : Space X}
    {f : X → Y → Bool}

theorem size (hv : 1 ⊔ columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V ⊔ E)
    (hb : 0 < b) (hV : dim V ≤ 2^l) (hP : dim P+1 ≤ b^2*l) (hE : dim E+1 ≤ b^4*l) :
    hilbert f l ≤ (4*b)^(l*2) := by
  let z := (2*(b:ℝ)^2)⁻¹
  obtain ⟨hp,ht,h₁,h₂⟩ := scales hb l
  have hz : 0 < z := hp
  have hu : hilbert f l ≤ cost P E V l :=
    ProductGrowth.mono ((power_le hv l).trans
      (mixed_powers le_sup_left he (le_sup_left.trans hv) l))
  have h₃ := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu)
    (pow_nonneg hz.le l)).trans ((term (cost P E V) hz.le l).trans (bound P E V hz.le ht l))
  have hm : Weighted.rate z^(dim P+1) ≤ (2:ℝ)^l :=
    (pow_le_pow_right₀ (rate_ge hz.le ht) hP).trans h₁
  have hn : Weighted.rate (z^2)^(dim E+1) ≤ (2:ℝ)^l :=
    (pow_le_pow_right₀ (rate_ge (sq_nonneg z) (show z^2 < 1 by nlinarith)) hE).trans h₂
  have hc : z^l*hilbert f l ≤ (2:ℝ)^l*(2^l*2^l) := by
    have hs := (rate_pos (show z^2 < 1 by nlinarith)).le
    apply h₃.trans
    exact mul_le_mul hm (mul_le_mul hn (by exact_mod_cast hV) (by positivity) (by positivity))
      (by positivity) (by positivity)
  have hd : (hilbert f l:ℝ) ≤ ((4:ℝ)*b)^(l*2) := by
    apply le_of_mul_le_mul_left _ (pow_pos hz l)
    apply hc.trans_eq
    rw [Nat.mul_comm l 2,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    congr 1
    unfold z
    field_simp
    ring
  exact_mod_cast hd

theorem structure_protocol [Fintype Y] (hv : 1 ⊔ columns f ≤ V)
    (he : V*V ≤ (1 ⊔ P)*V ⊔ E) (hb : 0 < b)
    (hV : dim V ≤ 2^l) (hP : dim P+1 ≤ b^2*l) (hE : dim E+1 ≤ b^4*l)
    {j t : ℕ} (hj : 4*b*l ≤ 2^j) (hr : (bitMatrix f).rank ≤ 4^(j+t)+1) :
    Computes f (Correlation.bits j t) := by
  have hl : 0 < l := by by_contra! hn; simp [show l=0 by omega] at hP
  exact (Power.all (f := f) ⟨l,4*b,hl,by positivity,hj,size hv he hb hV hP hE⟩).protocol hr

end LogRank.CorrectionPower
