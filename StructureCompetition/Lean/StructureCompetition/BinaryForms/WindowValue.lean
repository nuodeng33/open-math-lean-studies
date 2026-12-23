module

public import StructureCompetition.BinaryForms.WindowDerivative

/-! A contact in the vertical sector fixes the same sign on the entire almost-constant interval. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b t x y : ℝ}

open Classical in
theorem CriticalFrame.window_contact (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P)
    (hc : d<2*(contacts d P).ncard) :
    ∃ s∈verticalWindow t, Active d P s := by
  have hh := h.concentrated hb ht hl
  rw [←h.active_count] at hc
  have hn : ¬S.filter (fun s => Active d P s)⊆outsideAngles S t (π/8) :=
    fun hs => by have := Finset.card_le_card hs;omega
  obtain ⟨s,hs,he⟩ := Finset.not_subset.mp hn
  obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hs
  have hv : centerDist t s<π/8 := lt_of_not_ge (fun h' => he (Finset.mem_filter.mpr ⟨hs,h'⟩))
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hv
  refine ⟨chart t s,⟨by linarith only [h₁,pi_pos],by linarith only [h₂,pi_pos]⟩,?_⟩
  rw [Active,trace_chart]
  exact ha

theorem window_width (hx : x∈verticalWindow t) (hy : y∈verticalWindow t) : y-x≤2 := by
  unfold verticalWindow at hx hy
  linarith only [hx.1,hy.2,Real.pi_lt_d2]

theorem CriticalFrame.window_oscillation (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P)
    (hx : x∈verticalWindow t) (hy : y∈verticalWindow t) (hxy : x<y) :
    |traceForm d P y-traceForm d P x|≤2*exp (-69*d/1000) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy (trace_continuous _ _).continuousOn
    (fun z _ => trace_derivative h.form z)
  have hv := h.window_derivative hb ht hl
    (show z∈verticalWindow t from ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)] at hv
  rw [mul_comm (2:ℝ)]
  exact hv.trans (mul_le_mul_of_nonneg_left (window_width hx hy) (Real.exp_pos _).le)

theorem CriticalFrame.window_sign (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P)
    (hc : d<2*(contacts d P).ncard) :
    ∃ σ : ℝ, |σ|=1 ∧ ∀ x∈verticalWindow t,
      |traceForm d P x-σ|≤2*exp (-69*d/1000) := by
  obtain ⟨s,hs,ha⟩ := h.window_contact hb ht hl hc
  refine ⟨_,ha,fun x hx => ?_⟩
  rcases lt_trichotomy s x with hv|hv|hv
  · exact h.window_oscillation hb ht hl hs hx hv
  · rw [hv,sub_self,abs_zero]
    positivity
  rw [abs_sub_comm]
  exact h.window_oscillation hb ht hl hx hs hv

end
end StructureCompetition.BinaryForms
