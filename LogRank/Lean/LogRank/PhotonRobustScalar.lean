module

public import LogRank.PhotonScalar
public import LogRank.PhotonSpectrum

/-! A two-point comparison for a resolvent with excess controlled by
one direction. The mass assigned to the first outcome is allowed to be small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Real
variable {b δ : ℝ}

private theorem robust_resolvent (hb : 0 < b) (h : b ≤ δ) (hd : δ < 1)
    {t : ℝ} (ht : 0 < t) :
    b^2 / (δ*b + t*b) + (1-b)^2 / (1-δ*b + t*(1-b)) ≤
      1/(1+t) + b / ((δ+t)*(1+t)^2) := by
  have hδ := hb.trans_le h
  have hb' := h.trans_lt hd
  have h₀ : 0 < 1 - δ*b :=
    sub_pos.mpr ((mul_le_of_le_one_left hb.le hd.le).trans_lt hb')
  have h₁ : 0 < 1 - b := sub_pos.mpr hb'
  have h₂ : 0 < 1 - δ*b + t*(1-b) := by positivity
  have he : b^2 / (δ*b + t*b) + (1-b)^2 / (1-δ*b + t*(1-b)) =
      1/(1+t) + b / ((δ+t)*(1+t)^2) *
        ((1-δ)^2*(1+t) / (1-δ*b + t*(1-b))) := by
    rw [← add_mul, sq b, mul_div_mul_right _ _ hb.ne']
    generalize hc : 1-δ*b + t*(1-b) = c at h₂ ⊢
    field_simp
    rw [← hc]
    ring
  rw [he]
  apply add_le_add le_rfl
  apply mul_le_of_le_one_right (by positivity)
  apply (div_le_one h₂).mpr
  have hx : (1-δ)^2 ≤ 1-b := by
    nlinarith only [h, mul_nonneg hδ.le (sub_nonneg.mpr hd.le)]
  have hy : 1-b ≤ 1-δ*b := sub_le_sub_left (mul_le_of_le_one_left hb.le hd.le) _
  rw [mul_add, mul_one, mul_comm _ t]
  exact add_le_add (hx.trans hy) (mul_le_mul_of_nonneg_left hx ht.le)

private theorem robust_log (hb : 0 < b) (h : b ≤ δ) (hd : δ < 1) :
    b * (log (1/δ) - 1) ≤ b * log (b/(δ*b)) + (1-b) * log ((1-b)/(1-δ*b)) := by
  have hδ := hb.trans_le h
  have hb' := h.trans_lt hd
  have h₀ : 0 < 1 - δ*b :=
    sub_pos.mpr ((mul_le_of_le_one_left hb.le hd.le).trans_lt hb')
  have h₁ : 0 < 1 - b := sub_pos.mpr hb'
  have hu := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos h₀ h₁)) h₁.le
  rw [mul_sub, mul_div_cancel₀ _ h₁.ne', mul_one, log_div h₀.ne' h₁.ne'] at hu
  rw [show b / (δ*b) = 1/δ by simpa only [one_mul] using mul_div_mul_right (1:ℝ) δ hb.ne',
      log_div h₁.ne' h₀.ne']
  linarith only [hu, mul_nonneg hδ.le hb.le]

theorem robust_scalar {I : Type} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp₁ : ∑ i, p i = 1) (hpq : ∀ i, 0 < p i → 0 < q i)
    (hb : 0 < b) (h : b ≤ δ) (hd : δ < 1)
    (hr : ∀ t : ℝ, 0 < t → 1/(1+t) + b / ((δ+t)*(1+t)^2) ≤
      ∑ i, (p i)^2 / (q i + t * p i)) :
    b * (log (1/δ) - 1) ≤ ∑ i, p i * log (p i / q i) := by
  let u : Bool → ℝ := fun i => if i then b else 1-b
  let v : Bool → ℝ := fun i => if i then δ*b else 1-δ*b
  have hδ := hb.trans_le h
  have hb' := h.trans_lt hd
  have hu (i : Bool) : 0 ≤ u i := by
    cases i
    · exact sub_nonneg.mpr hb'.le
    exact hb.le
  have hv (i : Bool) : 0 < v i := by
    cases i
    · exact sub_pos.mpr ((mul_le_of_le_one_left hb.le hd.le).trans_lt hb')
    exact mul_pos hδ hb
  have hu₁ : ∑ i, u i = 1 := by
    rw [Fintype.sum_bool]
    change b + (1-b) = 1
    ring
  have ht : b * (log (1/δ) - 1) ≤ ∑ i, u i * log (u i / v i) := by
    rw [Fintype.sum_bool]
    exact robust_log hb h hd
  refine ht.trans (scalar p q u v hp hq hu (fun i => (hv i).le) hp₁ hu₁ hpq
      (fun i _ => hv i) ?_)
  intro t ht
  rw [Fintype.sum_bool]
  exact (robust_resolvent hb h hd ht).trans (hr t ht)

end LogRank.Photon
