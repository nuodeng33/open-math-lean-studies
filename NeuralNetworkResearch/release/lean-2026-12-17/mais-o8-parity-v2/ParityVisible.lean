import ParityBlank

/-! Exact §4–5 cutoff, on the physical phase difference sets. This does
not require the two-recurrent-gate theorem or the classification of rays
with a strictly positive top. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter MeasureTheory
open scoped Topology
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {S : State}

def different (η : ℝ) := plus η ∪ minus η

theorem fixed_same (hf : Fixed (fun n => Z η n S)) : S ∉ different η := by
  intro hk
  rcases hf with h|h
  · have hg (j : ℕ) : S ∈ phase η j := (parity_time j).eventually h
    rcases hk with hl|hr
    · exact hl.2 (hg 1)
    · exact hr.2 (hg 0)
  · have hg (j : ℕ) : S ∉ phase η j := by
      intro hh
      obtain ⟨_,hz,hu⟩ := (((parity_time j).eventually h).and hh).exists
      exact hz hu
    rcases hk with hl|hr
    · exact hg 0 hl.1
    · exact hg 1 hr.1

theorem strict_visible (hu : Tendsto (fun n => u (Z η n S)) atTop (𝓝 U))
    (hw : gate U (probe L) ≠ 0) (hd : S ∈ different η) : 0 < gate U (probe L) := by
  rcases lt_or_gt_of_ne hw with hn|hp
  · apply False.elim (fixed_same _ hd)
    right
    have ht : Tendsto (fun n => gate (u (Z η n S)) (probe L)) atTop (𝓝 (gate U (probe L))) :=
      (show Continuous (fun r => gate r (probe L)) by unfold gate;fun_prop).continuousAt.tendsto.comp hu
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with i hi
    intro hb
    exact hi.not_ge ((hit_iff η i S).mp hb).2.le
  · exact hp

def VisibleEnd (η : ℝ) (S : State) (U : Hidden) :=
  ToEnd η (fun n => Z η n S) U ∧ Alternates (fun n => Z η n S) ∧
  balanced U ∧ (∃ i : Site, g U i = 0) ∧ 0 < gate U (probe L) ∧
  1/((256:ℝ)*L^2) < limitQ η U - 1 ∧ limitQ η U - 1 < 1 ∧
  size U+127/64*(a S)^2 ≤ energy (unpack S) ∧
  (energy (unpack S) ≤ 47/η → ∃ i : Site, c i=L ∧ 0 < g U i)

theorem phase_endpoints :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ∀ᵐ S : State ∂volume,
    S ∈ different η → ∃ U, VisibleEnd η S U := by
  filter_upwards [thermal_tight,endpoint_window,gt_mem_nhds ηA_pos] with η ht hw he'
  intro he
  filter_upwards [hw he,clean_readouts η,no_frozen_endpoint he] with S h1 ha hn
  intro hd
  have hy := physical_motion η S
  have hr : Reverses (fun n => Z η n S) := by
    by_contra h
    exact fixed_same (fixed_sign_fixed he he'.le hy (not_reversing ha h)) hd
  obtain ⟨hz,U,hu,hlo,hhi,hf⟩ := h1 hr
  have hl := alternating_live he he'.le hy hf hu
  have htie := recurrent_tie hu (hn U hz hu hl)
  have hb := finite_balance he hy hz hu
  have hv := strict_visible hu (endpoint_probe_ne hb htie hl) hd
  have hy' : ToEnd η (fun n => Z η n S) U := ⟨hy,ha,hr,hz,hu⟩
  have hh : size U + 127/64*(a S)^2 ≤ energy (unpack S) := by
    have h := (ht he).1 _ _ hy' 0
    rw [show spent η (fun n => Z η n S) 0 = 0 by simp [spent], add_zero] at h
    exact h
  refine ⟨U,hy',hf,hb,htie,hv,hlo,hhi,hh,?_⟩
  intro he0
  by_contra! h
  have hq : 1 < limitQ η U := by
    have hh' : 0 < 1/((256:ℝ)*L^2) := by norm_num [L]
    linarith only [hlo,hh']
  linarith only [blank_expensive he h hb hl hv.le hq,he0,hh,sq_nonneg (a S)]

end MAIS.CoinLine.Parity
