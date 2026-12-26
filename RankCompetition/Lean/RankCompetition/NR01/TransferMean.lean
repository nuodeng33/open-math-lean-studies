module

public import RankCompetition.NR01.TransferBranch

/-! The normalized power mean is differentiable and has the required
disk constraint. The derivative is a convex combination of the branch
derivatives in logarithmic coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

variable {ι : Type*} {z : Pt} {s : Finset ι} {f : ι → Field} {c : ℝ} {p : ℕ}

lemma mean_disk {w x y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, (x i)^2 + (y i)^2 ≤ 1)
    (ha : 0 < ∑ i ∈ s, w i) :
    ((∑ i ∈ s, w i * x i)/(∑ i ∈ s, w i))^2 +
      ((∑ i ∈ s, w i * y i)/(∑ i ∈ s, w i))^2 ≤ 1 := by
  let X := (∑ i ∈ s, w i * x i)/(∑ i ∈ s, w i)
  let Y := (∑ i ∈ s, w i * y i)/(∑ i ∈ s, w i)
  have h₀ (i) (hi : i ∈ s) :
      w i * x i * (2*X) + w i * y i * (2*Y) ≤ w i * (1+X^2+Y^2) := by
    have he : x i * (2*X) + y i * (2*Y) ≤ 1+X^2+Y^2 := by
      nlinarith [h i hi, sq_nonneg (X - x i),sq_nonneg (Y - y i)]
    simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left he (hw i hi)
  have e := Finset.sum_le_sum h₀
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul] at e
  rw [show (∑ i ∈ s, w i * x i) = X*(∑ i ∈ s, w i) from (div_mul_cancel₀ _ ha.ne').symm,
    show (∑ i ∈ s, w i * y i) = Y*(∑ i ∈ s, w i) from (div_mul_cancel₀ _ ha.ne').symm] at e
  change X^2+Y^2 ≤ 1
  apply le_of_mul_le_mul_left _ ha
  linarith only [e]

def powerSum (s : Finset ι) (f : ι → Field) (p : ℕ) (z : Pt) :=
  ∑ i ∈ s, (f i z)^p

def powerMean (s : Finset ι) (f : ι → Field) (p : ℕ) (c : ℝ) (z : Pt) :=
  (1/c) * (powerSum s f p z)^((p:ℝ)⁻¹)

lemma Gauge.pow_jet {m : Field} (hm : Gauge m z) (hp : p ≠ 0) :
    Jet (fun y => m y ^ p) z (p*(m z^p*qx m z)) (p*(m z^p*qt m z + m z^p)) := by
  have h := hm.jet.comp ((hasDerivAt_id' (m z)).pow p)
  have he : m z^(p-1)*m z = m z^p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
  apply h.adjust <;> rw [← he] <;> ring

lemma powerSum_pos (hs : s.Nonempty) (h : ∀ i ∈ s, Gauge (f i) z) :
    0 < powerSum s f p z := by
  exact Finset.sum_pos (fun i hi => pow_pos (h i hi).pos p) hs

lemma powerSum_jet (h : ∀ i ∈ s, Gauge (f i) z) (hp : p ≠ 0) :
    Jet (powerSum s f p) z (p*(∑ i ∈ s, (f i z)^p * qx (f i) z))
      (p*((∑ i ∈ s, (f i z)^p * qt (f i) z) + powerSum s f p z)) := by
  apply (Jet.sum s (fun i hi => (h i hi).pow_jet hp)).adjust
  · rw [Finset.mul_sum]
  rw [← Finset.mul_sum, sum_add_distrib]
  rfl

lemma powerMean_gauge (hs : s.Nonempty) (h : ∀ i ∈ s, Gauge (f i) z)
    (hp : p ≠ 0) (hc : 0 < c) : Gauge (powerMean s f p c) z := by
  have ha := powerSum_pos (p := p) hs h
  have hb := Real.rpow_pos_of_pos ha ((p:ℝ)⁻¹)
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨mul_pos (one_div_pos.mpr hc) hb, ?_, ?_⟩
  · have hd : Once (powerSum s f p) z :=
      ContDiffAt.sum fun i hi => ContDiffAt.pow (h i hi).reg p
    exact contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne hd ha.ne')
  · let X := ∑ i ∈ s, (f i z)^p * qx (f i) z
    let Y := ∑ i ∈ s, (f i z)^p * qt (f i) z
    have hj := ((powerSum_jet h hp).comp
      (Real.hasDerivAt_rpow_const (p := (p:ℝ)⁻¹) (.inl ha.ne'))).scale (1/c)
    have hq : qx (powerMean s f p c) z = X / powerSum s f p z := by
      unfold qx powerMean X
      rw [hj.dx, Real.rpow_sub_one ha.ne']
      field_simp
    have hr : qt (powerMean s f p c) z = Y / powerSum s f p z := by
      unfold qt powerMean Y
      rw [hj.dt, Real.rpow_sub_one ha.ne']
      field_simp
      ring
    rw [hq, hr]
    exact mean_disk (s := s) (w := fun i => (f i z)^p) (x := fun i => qx (f i) z)
      (y := fun i => qt (f i) z)
      (fun i hi => (pow_pos (h i hi).pos p).le) (fun i hi => (h i hi).disk) ha

lemma powerMean_pow (hs : s.Nonempty) (h : ∀ i ∈ s, Gauge (f i) z)
    (hp : p ≠ 0) (hc : 0 < c) :
    (c * powerMean s f p c z)^p = powerSum s f p z := by
  unfold powerMean
  rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul,
      Real.rpow_inv_natCast_pow (powerSum_pos hs h).le hp]

lemma powerMean_lower (hs : s.Nonempty) (h : ∀ i ∈ s, Gauge (f i) z)
    (hp : p ≠ 0) (hc : 0 < c) {i : ι} (hi : i ∈ s) :
    f i z ≤ c * powerMean s f p c z := by
  apply le_of_pow_le_pow_left₀ hp (mul_pos hc (powerMean_gauge hs h hp hc).pos).le
  rw [powerMean_pow hs h hp hc]
  exact single_le_sum (f := fun j => f j z ^ p) (fun j hj => (pow_pos (h j hj).pos p).le) hi

lemma powerMean_upper (hs : s.Nonempty) (h : ∀ i ∈ s, Gauge (f i) z)
    (hp : p ≠ 0) (hc : 0 < c) (hn : (s.card:ℝ) ≤ c^p)
    {d : ℝ} (hd : ∀ i ∈ s, f i z ≤ d) :
    powerMean s f p c z ≤ d := by
  obtain ⟨i,hi⟩ := hs
  have hd' := lt_of_lt_of_le (h i hi).pos (hd i hi)
  apply le_of_mul_le_mul_left _ hc
  apply le_of_pow_le_pow_left₀ hp (mul_pos hc hd').le
  rw [powerMean_pow ⟨i,hi⟩ h hp hc,mul_pow]
  have e := Finset.sum_le_sum (s := s) (fun j hj => pow_le_pow_left₀ (h j hj).pos.le (hd j hj) p)
  rw [sum_const,nsmul_eq_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right hn (pow_pos hd' p).le)

end RankCompetition.NR01.Transfer
