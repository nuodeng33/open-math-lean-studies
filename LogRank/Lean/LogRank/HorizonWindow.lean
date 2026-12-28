module

public import LogRank.FastInvInverse

/-! At each order use the projected probe or a direct bound before projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Square Square.Fast
open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k N : ℕ} {f v : Coef Z d}
    {η : ℝ} {P : Op Z d}

theorem alternative_window (hd : 1 ≤ d) (hk : k+k = d) (hf : en f ≤ 1)
    (hz : f (empty Z d) = 0) (hv : en v ≤ 1) (he : 0 < η)
    (hb : amp N * η ≤ 16) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d →
      (∀ H : Op Z d, Moment.Contractive H →
        en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) ∨
      (∀ H : Op Z d, Moment.Contractive H → (∀ i, H (empty Z d) i = 0) →
        en (read H (concat f f) s) ≤ ((d:ℝ)+1)*η)) :
    WindowAll f v k N η := by
  intro j hj
  apply output_le hk (mul_nonneg (amp_pos _).le he.le)
  intro s hs
  cases s with
  | zero =>
    rw [en_sum,Fintype.sum_unique,read_nil,concat_nil,hz,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    have h₁ := amp_pos j
    have h₂ := radix_pos d
    positivity
  | succ s =>
    rcases hw _ (by omega) hs with htest|hfree
    · exact read_price hd hs hf hv (stage_probe v j) (amp_ge j) he
        ((mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hb) hp hr
        (htest _ (stage_probe v j).short)
    refine (hfree _ (stage_probe v j).short (stage_probe v j).empty).trans ?_
    have hr' : (d:ℝ)+1 ≤ radix d := by unfold radix; linarith [Nat.cast_nonneg (α := ℝ) d]
    exact mul_le_mul (hr'.trans (le_self_pow₀ (radix_ge d) (by omega)))
      (le_mul_of_one_le_left he.le (amp_ge _)) he.le (pow_nonneg (radix_pos d).le _)

theorem alternative (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d →
      (∀ H : Op Z d, Moment.Contractive H →
        en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) ∨
      (∀ H : Op Z d, Moment.Contractive H → (∀ i, H (empty Z d) i = 0) →
        en (read H (concat f f) s) ≤ ((d:ℝ)+1)*η)) :
    |f ⬝ᵥ v|^4 ≤ radix d ^ (60*d) * η := by
  rcases le_total η 1 with hη|hη
  · obtain ⟨N,hN,hB⟩ := window_length he hη
    exact invert_window hd hf hv hc hz hk hkd he hN
      (alternative_window hd hkd hf hz hv he hB hp hr hw)
  have hh : (f ⬝ᵥ v)^2 ≤ 1 := (Angle.cs f v).trans
    ((mul_le_of_le_one_right (en_nn _) hv).trans hf)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  exact (pow_le_one₀ (sq_nonneg _) hh).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (radix_ge d)) hη)

end LogRank.Horizon
