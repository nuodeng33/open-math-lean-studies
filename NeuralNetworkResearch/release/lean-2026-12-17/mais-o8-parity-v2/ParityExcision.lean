import ParityFloor
import ParityNegEntry

/-! The only classification input to excision is the selected-ray
    conclusion for almost every low-energy visible endpoint. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Set Filter
open scoped Topology ENNReal

variable {η s δ R ε d : ℝ} {S : State}

def RayInput (η : ℝ) : Prop :=
  ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
    ∃ s > (0:ℝ), U = terminal η s

theorem cheap_arc (he : 0 < η) (hs : 0 < s)
    (hv : VisibleEnd η S (terminal η s)) (hc : energy (unpack S) < topCost η) :
    Qlo < qRay s ∧ qRay s ≤ Qhi := by
  obtain ⟨_,_,_,_,_,hl,_,hu,_⟩ := hv
  obtain ⟨_,_,hq,ht,_⟩ := terminal_spec he hs
  rw [hq] at hl
  have h1 : tRay η s < topCost η := by rw [ht] at hu;nlinarith only [hu,hc,sq_nonneg (a S)]
  have h2 := (div_lt_div_iff_of_pos_right he).mp h1
  have h3 := (mul_lt_mul_iff_left₀ constants.2.1).mp h2
  have h4 := (lt_div_iff₀ constants.1).mp h3
  refine ⟨?_,?_⟩
  · simpa [Qlo,L] using hl
  · unfold qRay;linarith

theorem small_first (hR : 0 < R) (h : distSq (terminal η s) S < R^2) : a S < R := by
  have hp : 0 ≤ size (u S - terminal η s) := by unfold size;positivity
  unfold distSq at h
  nlinarith [sq_nonneg (a S-R)]

theorem excision :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η →
      ∀ δ R ε : ℝ, 0 < δ → 0 < R → 0 < ε → ∃ b c : ℝ, b ∈ Good η ∧ b < c ∧
        c < topCost η ∧ ∀ᵐ S : State ∂volume,
        S ∈ minus η → energy (unpack S) < c → S ∈ NegEntry η δ R ε := by
  filter_upwards [good_patch,phase_endpoints,localization (d:=1) zero_lt_one le_rfl]
    with η hp hv hl
  intro he hr δ R ε hδ hR hε
  obtain ⟨d,hd,hu⟩ := hl he (47/η) (min ε (R^2)) (by positivity)
  obtain ⟨b,c,hb,hbc,htop,hfloor⟩ := separate (hp he) he (lt_min hδ hd)
  refine ⟨b,c,hb,hbc,htop,?_⟩
  filter_upwards [hr,hv he,terminal_floor hfloor] with S hsel hend hf
  intro hm hc
  have hhi := hc.trans htop
  have hmax := (hhi.trans (cost_room he).2.2).le
  obtain ⟨U,hU⟩ := hend (.inr hm)
  obtain ⟨s,hs,rfl⟩ := hsel U hU hmax
  obtain ⟨hlo,hup⟩ := cheap_arc he hs hU hhi
  have ha := (terminal_arc he hs).mpr ⟨hlo.le,hup⟩
  have hz := hf hm _ hU.1
  have hdiff : energy (unpack S)-size (terminal η s) < min δ d :=
    by linarith only [hc,hz]
  have hx := hu _ _ hU.1 ha hmax (lt_min_iff.mp hdiff).2
  have htrace := trace_of_end he hs hU.1 hlo hup hx.1
  have hfirst := small_first hR (lt_min_iff.mp (hx.2.2 1).1).2
  refine ⟨htrace,(local_sign hU hx.1).2.mp hm,hfirst,?_,?_⟩
  · rw [closeTo,endpoint_spec he hU.1,← (terminal_spec he hs).2.2.2.1]
    exact (lt_min_iff.mp hdiff).1
  · rw [endpoint_spec he hU.1]
    exact (lt_min_iff.mp (hx.2.2 0).1).1

end MAIS.CoinLine.Parity.Original
