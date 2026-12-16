import ParityTrace

/-! Physical entry events. No assumption that a terminal cutoff holds
    also at initialization; initial energy and excess are controlled separately. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Filter MeasureTheory Real Finset
open scoped Topology
attribute [local irreducible] pattern live

variable {η s d δ R : ℝ} {S : State} {U : Hidden}

theorem trace_arc (he : 0 < η) (h : Trace η S) :
    arc η (terminal η (endpoint η S)) := (terminal_arc he h.1).mpr ⟨h.2.1.le,h.2.2.1⟩

theorem trace_visible (he : 0 < η) (ht : Tight η) (h : Trace η S) :
    VisibleEnd η S (terminal η (endpoint η S)) := by
  let s := endpoint η S
  have hs : 0 < s := h.1
  have hr : 0 < s/√η := by positivity
  have hy := trace_end h
  obtain ⟨hb,hp,hq,_,_⟩ := terminal_spec he hs
  have hh := ht.1 _ _ hy 0
  simp only [spent,range_zero,sum_empty,add_zero] at hh
  refine ⟨hy,Eventually.of_forall (trace_flip h),hb,?_,hp,?_,?_,hh,?_⟩
  · obtain ⟨i,⟨hip,hic⟩,_⟩ := encoding_bijective (L:=L) 260 12 (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨i,(tied_ray hr i).mpr ⟨1,le_rfl,by decide,hic,hip⟩⟩
  · rw [hq]
    simpa [L,Qlo] using h.2.1
  · rw [hq]
    exact h.2.2.1.trans_lt (by norm_num [Qhi])
  · intro _
    obtain ⟨i,⟨hip,hic⟩,_⟩ := encoding_bijective (L:=L) 600 L (by decide) (by decide)
      le_rfl (by decide)
    exact ⟨i,hic,(top_ray hr hic).mpr hip.ge⟩

def closeTo (η δ : ℝ) (S : State) :=
  energy (unpack S) - tRay η (endpoint η S) < δ

def Guarded (η d δ : ℝ) :=
  ∀ S : State, Trace η S → closeTo η δ S →
    VisibleEnd η S (terminal η (endpoint η S)) ∧
    localized d 1 η (fun n => Z η n S) (terminal η (endpoint η S)) ∧
    (∀ n, a (Z η n S) < 0 → live L (u (Z η n S)) = pattern Length827Bridge.full) ∧
    energy (unpack (Z η 1 S)) ≤ energy (unpack S)

theorem entry_spec (h : Guarded η d δ) (hx : S ∈ Entry η δ R) :
    0 < a S ∧ a S < R ∧ 0 < endpoint η S ∧
    VisibleEnd η S (terminal η (endpoint η S)) ∧
    localized d 1 η (fun n => Z η n S) (terminal η (endpoint η S)) ∧
    (∀ n, a (Z η n S) < 0 → live L (u (Z η n S)) = pattern Length827Bridge.full) := by
  obtain ⟨hv,hl,hf,_⟩ := h S hx.1 hx.2.2.2
  exact ⟨hx.2.1,hx.2.2.1,hx.1.1,hv,hl,hf⟩

theorem into_entry (he : 0 < η) (h : Guarded η d δ) (ht : Trace η S)
    (ha : a S < 0) (ha' : a (Z η 1 S) < R) (hc : closeTo η δ S) :
    Z η 1 S ∈ Entry η δ R ∧ endpoint η (Z η 1 S) = endpoint η S := by
  have hr := reset_endpoint he (trace_end ht)
  refine ⟨⟨shift_trace he ht,(trace_flip ht 0).mpr ha.not_gt,ha',?_⟩,hr⟩
  rw [hr]
  exact (sub_le_sub (h S ht hc).2.2.2 (le_refl _)).trans_lt hc

theorem guarded (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → ∃ δ > (0:ℝ), Guarded η d δ := by
  filter_upwards [thermal_tight,negative_mask,localization hd hd',
    below (b:=(1:ℝ)/10^10) (fun η => 3000000*η^2) (by fun_prop) (by norm_num)]
    with η ht hn hu hb
  intro he
  let A := 47/η+1
  obtain ⟨δ,hδ,hf⟩ := hn he A
  obtain ⟨ε,hε,hl⟩ := hu he A 1 zero_lt_one
  refine ⟨min 1 (min δ ε),by positivity,fun S h hc => ?_⟩
  obtain ⟨h1,h2,h3⟩ := (lt_min_iff.mp hc).imp_right lt_min_iff.mp
  have hs := h.1
  have hy := trace_end h
  have hw := trace_arc he h
  obtain ⟨_,_,_,heq,hcap⟩ := terminal_spec he hs
  have hu' := hcap (h.2.2.1.trans (by norm_num [Qhi]))
  have hi : energy (unpack S) ≤ A := by unfold A;linarith only [hu',h1]
  rw [←heq] at h3
  have hx := hl _ _ hy hw hi h3
  refine ⟨trace_visible he (ht he) h,hx,hf _ _ hs hy hw hi h2,?_⟩
  obtain ⟨hut,hus⟩ := arc_spec hw
  have hr := (hx.2.2 0).2.2.2.2.trans (div_le_div_of_nonneg_right hd' (by positivity))
  have hh := (band_step (d:=1) zero_lt_one le_rfl he hb hy hx.1 hut hus 0 hr).2.1
  simp only [sub_self,zero_mul,sub_nonneg] at hh
  exact hh

end MAIS.CoinLine.Parity.Original
