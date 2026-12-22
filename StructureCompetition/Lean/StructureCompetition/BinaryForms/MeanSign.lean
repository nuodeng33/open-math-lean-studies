module

public import StructureCompetition.BinaryForms.RealRoots
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The sign of a local increment is determined by the analytic derivative at the moving endpoint. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {f g : ℝ → ℝ} {t : ℝ}

theorem sign_ratio (q : ℝ → ℝ) (hc : Continuous q) (hne : ∀ u∈Ioc (0:ℝ) 1, q u≠0)
    {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) : 0<q a/q 1 := by
  have h₁ := hne 1 ⟨zero_lt_one,le_rfl⟩
  have h : 0<q a*q 1 := by
    by_contra! h
    have hcont : Continuous (fun u => q u*q 1) := hc.mul continuous_const
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ha.2.le hcont.continuousOn
      (show (0:ℝ)∈Icc (q a*q 1) (q 1*q 1) from ⟨h,mul_self_nonneg _⟩)
    exact (mul_ne_zero (hne u ⟨ha.1.trans_le hu.1,hu.2⟩) h₁) he
  exact (show 0<q a*q 1/(q 1)^2 from div_pos h (sq_pos_of_ne_zero h₁)).trans_eq (by field_simp)

theorem short_segment {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[≠] t, P x) :
    ∀ᶠ x in 𝓝 t, x≠t → ∀ u∈Ioc (0:ℝ) 1, P (t+u*(x-t)) := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds t hr] with x hx hn u hu
  apply hb
  · rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hu.1]
    rw [Metric.mem_ball,Real.dist_eq] at hx
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt hx
  · change t+u*(x-t)≠t
    intro e
    exact mul_ne_zero hu.1.ne' (sub_ne_zero.mpr hn) (by linarith only [e])

theorem segment_sign (hc : Continuous g) (ha : AnalyticAt ℝ g t) :
    ∀ᶠ x in 𝓝 t, x≠t → ∀ u∈Ioo (0:ℝ) 1, ∃ c : ℝ, 0<c ∧ g (t+u*(x-t))=c*g x := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h|h
  · filter_upwards [h,short_segment (h.filter_mono nhdsWithin_le_nhds)] with x hx hh hn u hu
    exact ⟨1,zero_lt_one,by rw [hh hn u ⟨hu.1,hu.2.le⟩,hx,mul_zero]⟩
  filter_upwards [short_segment h] with x hx hn u hu
  have he : t+1*(x-t)=x := by ring
  have hs := sign_ratio (fun v => g (t+v*(x-t))) (hc.comp (by fun_prop)) (hx hn) hu
  have hn' := hx hn 1 ⟨zero_lt_one,le_rfl⟩
  rw [he] at hs hn'
  exact ⟨_,hs,(div_mul_cancel₀ _ hn').symm⟩

theorem slope_sign (hc : Continuous g) (ha : AnalyticAt ℝ g t)
    (hf : ∀ x, HasDerivAt f (g x) x) :
    ∀ᶠ x in 𝓝 t, ∃ c : ℝ, 0<c ∧ f x-f t=c*(x-t)*g x := by
  filter_upwards [segment_sign hc ha] with x hx
  by_cases e : x=t
  · exact ⟨1,zero_lt_one,by simp [e]⟩
  have hd (u : ℝ) :
      HasDerivAt (fun v => f (t+v*(x-t))) (g (t+u*(x-t))*(x-t)) u := by
    have ht : HasDerivAt (fun v => t+v*(x-t)) (x-t) u := by
      simpa using ((hasDerivAt_id' u).mul_const (x-t)).const_add t
    exact (hf _).comp _ ht
  obtain ⟨u,hu,hs⟩ := exists_hasDerivAt_eq_slope
    (fun v => f (t+v*(x-t))) (fun v => g (t+v*(x-t))*(x-t)) zero_lt_one
    (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
  obtain ⟨c,hc',he⟩ := hx e u hu
  rw [he,one_mul,add_sub_cancel,zero_mul,add_zero,sub_zero,div_one] at hs
  exact ⟨c,hc',hs.symm.trans (by ring)⟩

end
end StructureCompetition.BinaryForms
