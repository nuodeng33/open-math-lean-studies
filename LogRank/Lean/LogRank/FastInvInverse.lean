module

public import LogRank.FastInvApex

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k N : ℕ} {f v : Coef Z d}
    {η : ℝ} {P : Op Z d}

theorem pairing_price (hd : 1 ≤ d) :
    2312*(1+4*budget d) ≤ radix d ^ (60*d) := by
  have h : 11560 ≤ radix d ^ (10*d) := by
    have hh := pow_le_pow_left₀ (by norm_num) (radix_four hd) 10
    norm_num at hh
    exact (by linarith : 11560 ≤ radix d ^ 10).trans
      (pow_le_pow_right₀ (radix_ge d) (by omega))
  have hb := budget_ge d
  rw [show 60*d = 10*d+50*d by omega,pow_add]
  change _ ≤ _ * budget d
  linarith only [hb,mul_le_mul_of_nonneg_right h (zero_le_one.trans hb)]

theorem invert_window (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hN : 1 ≤ amp N * η) (hw : WindowAll f v k N η) :
    |f ⬝ᵥ v|^4 ≤ radix d ^ (60*d) * η := by
  obtain ⟨X,hX,hx,hcap⟩ := control hd hkd hk hf hc he hN hw
  have hN' : 1 ≤ wt N * Real.sqrt η := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (wt_pos _).le (Real.sqrt_nonneg _))).mp
    rw [one_pow,mul_pow,Real.sq_sqrt he.le]
    exact hN
  have hb := dot_bound hx hd hf hv hz hX (Real.sqrt_pos.mpr he) hN'
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hh := (scalar_square (Real.sqrt η) X).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.sq_sqrt he.le).le hcap) (by norm_num))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    ((by ring : _ = 2312*(1+4*budget d)*η).trans_le
      (mul_le_mul_of_nonneg_right (pairing_price hd) he.le))

theorem inverse (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    |f ⬝ᵥ v|^4 ≤ radix d ^ (60*d) * η := by
  rcases le_total η 1 with hη|hη
  · obtain ⟨N,hN,hB⟩ := window_length he hη
    exact invert_window hd hf hv hc hz hk hkd he hN
      (full_window hd hkd hf hz hv he hB hp hr hw)
  have hh : (f ⬝ᵥ v)^2 ≤ 1 := (Angle.cs f v).trans
    ((mul_le_of_le_one_right (en_nn _) hv).trans hf)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  exact (pow_le_one₀ (sq_nonneg _) hh).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (radix_ge d)) hη)

end LogRank.Square.Fast
