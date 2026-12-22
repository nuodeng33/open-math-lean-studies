module

public import StructureCompetition.BinaryForms.MeanSign

/-! One-sided sign control of the derivative near a contact, with no bound on its order of vanishing. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {f g : ℝ → ℝ} {t : ℝ} {d : ℕ} {P Q H : ℝ[X]}

def Crosses (f : ℝ → ℝ) (t : ℝ) := ∀ᶠ x in 𝓝 t, (x-t)*f x≤0

theorem Crosses.zero (h : Crosses f t) (hc : Continuous f) : f t=0 := by
  apply le_antisymm
  · apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t) (x := t))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hp
    exact nonpos_of_mul_nonpos_right hx (sub_pos.mpr hp)
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio t) (x := t))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hp
  by_contra! hn
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr hp) hn).not_ge hx

theorem Crosses.derivative_nonpos (h : Crosses f t) (hc : Continuous g) (ha : AnalyticAt ℝ g t)
    (hf : ∀ x, HasDerivAt f (g x) x) : ∀ᶠ x in 𝓝 t, g x≤0 := by
  have he := h.zero (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt))
  have hn : ∀ᶠ x in 𝓝 t, x≠t → g x≤0 := by
    filter_upwards [h,slope_sign hc ha hf] with x hx hh ne
    obtain ⟨c,hp,hg⟩ := hh
    rw [he,sub_zero] at hg
    rw [hg] at hx
    apply nonpos_of_mul_nonpos_right _ (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
    linarith only [hx]
  have h₀ : g t≤0 := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t) (x := t))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hp
    exact hx (show t<x from hp).ne'
  filter_upwards [hn] with x hx
  exact if e : x=t then e.symm ▸ h₀ else hx e

open scoped ContDiff

theorem trace_analytic (d : ℕ) (P : ℝ[X]) (t : ℝ) : AnalyticAt ℝ (traceForm d P) t :=
  (trace_smooth d P ω).contDiffAt.analyticAt

theorem contact_crosses (hp : Form d P) (hf : Feasible d P) (ha : Active d P t) :
    Crosses (fun x => traceForm d P t*traceForm d (rotor d P) x) t := by
  filter_upwards [slope_sign (trace_continuous d _) (trace_analytic d _ t)
      (trace_derivative hp)] with x hx
  obtain ⟨c,hc,e⟩ := hx
  have h := (le_abs_self (traceForm d P t*traceForm d P x))
  rw [abs_mul,show |traceForm d P t|=1 from ha,one_mul] at h
  have h₀ := (h.trans (trace_le d P x)).trans hf
  have he : traceForm d P t^2=1 := by
    rw [←sq_abs,show |traceForm d P t|=1 from ha,one_pow]
  apply nonpos_of_mul_nonpos_right _ hc
  linarith only [h₀,he,congrArg (traceForm d P t *·) e]

theorem inward_at_contact (hf : Feasible d P) (ha : Active d P t)
    (hq : ∀ᶠ x in 𝓝 t, traceForm d P t*traceForm d Q x≤0)
    (hh : ∀ᶠ x in 𝓝 t, traceForm d P t*traceForm d H x≤0) : InwardAt d P Q H t := by
  let a := traceForm d P t
  have hv : |a|=1 := ha
  have h₀ : 0<a*traceForm d (trial P Q H 0) t := by
    rw [trial_zero]
    change 0<a*a
    rw [←sq,←sq_abs,hv,one_pow]
    exact zero_lt_one
  have hc := (continuous_const (y := a)).mul (trial_continuous d P Q H)
  have ht := hc.continuousAt (x := (0,t)) |>.eventually (lt_mem_nhds h₀)
  have hs := (continuous_snd.continuousAt (x := ((0:ℝ),t))).eventually (hq.and hh)
  filter_upwards [ht,hs] with z hz h ht
  have hp : a*traceForm d P z.2≤1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,hv,one_mul]
    exact (trace_le _ _ _).trans hf
  change 0<a*traceForm d (trial P Q H z.1) z.2 at hz
  rw [←one_mul |traceForm d (trial P Q H z.1) z.2|,←hv,←abs_mul,
    abs_of_pos hz,trace_trial,hv]
  unfold a at *
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos ht.le h.1,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z.1) h.2]

end
end StructureCompetition.BinaryForms
