module

public import ConfluentAffine
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Turn a uniform Taylor estimate for the *raw analytic remainder* into
the divided estimate in the right quadrant required by IE28 §2.2.
There is no assumption that b/t stays bounded or that analytic division
by (b-t) has independently been formalized. -/
open Filter Topology

namespace IE28
noncomputable section

theorem quadrant_root_from_raw_derivative
    {r : ℕ} {e b C c : ℝ} (E : ℝ → ℝ) (P : ℝ)
    (he : 0 < e) (hb : 0 ≤ b) (hC : 0 ≤ C) (hc : C * max e b < c)
    (hdiag : E e = 0)
    (hD : ∀ x ∈ Set.Icc (min e b) (max e b), DifferentiableAt ℝ E x)
    (hR : ∀ x ∈ Set.Icc (min e b) (max e b), |deriv E x| ≤ C * (max e b)^(r+1))
    (hP : c * (e^r + b^r) ≤ |P|)
    (hF : (b-e)*P + E b = 0) : b = e := by
  have he' : e ∈ Set.Icc (min e b) (max e b) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hb' : b ∈ Set.Icc (min e b) (max e b) := ⟨min_le_right _ _, le_max_right _ _⟩
  have H := (convex_Icc (min e b) (max e b)).norm_image_sub_le_of_norm_deriv_le hD
    (fun x hx => by simpa only [Real.norm_eq_abs] using hR x hx) he' hb'
  rw [hdiag, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at H
  by_contra hn
  have hm : 0 < max e b := he.trans_le (le_max_left _ _)
  have hcp : 0 < c := (mul_nonneg hC hm.le).trans_lt hc
  have hpow : (max e b)^r ≤ e^r+b^r := by
    rcases le_total e b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg he.le _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hb _)
  have hsmall : C*(max e b)^(r+1) < c*(e^r+b^r) := by
    rw [pow_succ',← mul_assoc]
    exact (mul_lt_mul_of_pos_right hc (pow_pos hm r)).trans_le
      (mul_le_mul_of_nonneg_left hpow hcp.le)
  have H' : E b = -(b-e)*P := by linarith only [hF]
  rw [H', abs_mul, abs_neg, mul_comm |b-e|] at H
  have hcancel := le_of_mul_le_mul_right H (abs_pos.mpr (sub_ne_zero.mpr hn))
  exact (not_lt_of_ge (hP.trans hcancel)) hsmall

/-- Explicit practical smallness: bounds on pure endpoint coefficients of the
homogeneous quotient and a raw-remainder derivative bound on the quadrant
suffice on a common punctured neighborhood. -/
theorem eventual_quadrant_root_from_raw {r : ℕ} (F P E : ℝ × ℝ → ℝ)
    {C c δ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hF : ∀ p, 0 < p.1 → 0 ≤ p.2 → max p.1 p.2 < δ →
      F p = (p.2-p.1) * P p + E p)
    (hdiag : ∀ x, 0 < x → x < δ → F (x,x) = 0)
    (hP : ∀ p, 0 < p.1 → 0 ≤ p.2 → max p.1 p.2 < δ → c*(p.1^r+p.2^r) ≤ |P p|)
    (hD : ∀ a x, 0 < a → 0 ≤ x → max a x < δ →
      DifferentiableAt ℝ (fun y => E (a,y)) x ∧
        |deriv (fun y => E (a,y)) x| ≤ C*(max a x)^(r+1)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → 0 < p.2 → F p = 0 → p.2 = p.1 := by
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hm0 : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0,0) := hm.continuousAt
  have hlim : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using hm0.tendsto
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), max p.1 p.2 < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  have hlim' : Tendsto (fun p : ℝ × ℝ => C*max p.1 p.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlim
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), C*max p.1 p.2 < c :=
    hlim'.eventually (gt_mem_nhds hc)
  filter_upwards [hu,hv] with p hnear hsmall
  intro ha hb hz
  have hd := hF (p.1,p.1) ha ha.le (by rw [max_self]; exact (le_max_left _ _).trans_lt hnear)
  rw [hdiag p.1 ha ((le_max_left _ _).trans_lt hnear),sub_self,zero_mul,zero_add] at hd
  have hh (x : ℝ) (hx : x ∈ Set.Icc (min p.1 p.2) (max p.1 p.2)) :
      DifferentiableAt ℝ (fun y => E (p.1,y)) x ∧
        |deriv (fun y => E (p.1,y)) x| ≤ C*(max p.1 p.2)^(r+1) := by
    have hx0 : 0 ≤ x := (le_min ha.le hb.le).trans hx.1
    have hm : max p.1 x ≤ max p.1 p.2 := max_le (le_max_left _ _) hx.2
    have hr := hD p.1 x ha hx0 (hm.trans_lt hnear)
    exact ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.le.trans (le_max_left _ _)) hm _) hC)⟩
  exact quadrant_root_from_raw_derivative (fun x => E (p.1,x)) (P p) ha hb.le hC hsmall hd.symm
    (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2) (hP p ha hb.le hnear)
    ((hF p ha hb.le hnear).symm.trans hz)

#print axioms IE28.quadrant_root_from_raw_derivative
#print axioms IE28.eventual_quadrant_root_from_raw

end
end IE28
