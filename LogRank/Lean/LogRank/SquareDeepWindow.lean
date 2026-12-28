module

public import LogRank.SquareDeepMeasure

/-! Allowing the unprojected mass does not change the finite window price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {d k n N : ℕ} {t ε : ℝ}
    {v f : Key Z d → ℝ} {P H : Op Z d}

theorem Probe.unprojected_charge (h : Probe v t H) (ht : 1 ≤ t) (he : 0 < ε)
    (hb : t*ε ≤ 16) (hv : en v ≤ 1) (hf : en f ≤ 1) (hd : 1 ≤ d) (hn : n ≤ d)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hs : en (read (P*H) (concat f f) n) ≤ ε^2*(1+Angle.mass H)) :
    en (read H (concat f f) n) ≤ basePrice d * t * ε := by
  let x := read H (concat f f) n
  let y := read (P*H) (concat f f) n
  have hx : en x ≤ 2 * (en (x-y)+en y) := by simpa using en_add (x-y) y
  have h₁ : en (x-y) ≤ 4^d * (d+2) * cutFee d * (ε^2*t^2) :=
    h.perturbation hf hn hp hr
  have hm : 1+Angle.mass H ≤ t^2*((d:ℝ)+2) := by
    linarith only [h.mass hv,one_le_pow₀ (n := 2) ht]
  have h₂ : en y ≤ 4^d * (d+2) * cutFee d * (ε^2*t^2) := by
    apply (hs.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans
    have ha := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := d) (show (1:ℝ) ≤ 4 by norm_num)) (cutFee_ge d)
    exact (le_mul_of_one_le_left (by positivity) ha).trans_eq (by ring)
  have hh : en x ≤ 10 * 4^d * ((d:ℝ)+2) * cutFee d * (ε^2*t^2) := by
    linarith only [hx,h₁,h₂,en_nn x]
  apply hh.trans
  rw [mul_assoc (basePrice d)]
  have ht' := mul_nonneg (zero_le_one.trans ht) he.le
  have h₃ := mul_le_mul_of_nonneg_right hb ht'
  have hc := zero_le_one.trans (cutFee_ge d)
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 10 * 4^d * ((d:ℝ)+2) * cutFee d)
  have h₅ := mul_le_mul_of_nonneg_right (projection_charge d hd) ht'
  nlinarith only [h₄,h₅]

theorem deep_window (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hkd : 2*k ≤ d) (he : 0 < ε) (hN : amp N * ε ≤ 16)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hw : ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H →
      en (read (P*H) (concat f f) (s+s)) ≤ ε^2*(1+Angle.mass H)) :
    Window f v k N ε := by
  intro s hs hsk j hj
  have hb := (mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hN
  exact (stage_probe v j).unprojected_charge (amp_ge j) he hb hv hf hd (by omega)
    hp hr (hw s hs hsk _ (stage_probe v j).short)

theorem deep_inversion (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hw : ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H →
      en (read (P*H) (concat f f) (s+s)) ≤ ε^2*(1+Angle.mass H)) :
    |f ⬝ᵥ v|^4 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  rcases le_total ε 1 with hε|hε
  · obtain ⟨N,hN,hB⟩ := window_length he hε
    exact (inversion_window hd hf hv hc hz hk hkd he hN
      (deep_window hd hf hv hkd he hB hp hr hw)).trans
      (mul_le_mul_of_nonneg_right (windowConstant_bound d k (by omega)) he.le)
  have hh : (f ⬝ᵥ v)^2 ≤ 1 := (Angle.cs f v).trans
    ((mul_le_of_le_one_right (en_nn _) hv).trans hf)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  exact (pow_le_one₀ (sq_nonneg _) hh).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hε)

end LogRank.Square
