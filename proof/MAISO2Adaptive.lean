module

public import MAISO2FourProfiles
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

/-! A strategy draws a contingent plan before sampling. Its arbitrary joint
distribution on action and estimate tables represents private random tapes,
including fresh correlated randomization at any history. No finite-support,
continuity, nonadaptivity, or deterministic decoding restriction is imposed.
Query times run to a fixed budget (unused calls may be ignored). -/
open Set MeasureTheory
open scoped BigOperators Classical
namespace MAIS.O2.Example
noncomputable section

abbrev Hist := List Bool
abbrev Script := (Hist → Query) × (Hist → Coin)
abbrev Strategy := {ν : Measure Script // IsProbabilityMeasure ν}
abbrev World (δ : ℝ) := {u : ℝ × Policy // u.1 ∈ window ∧ Legal u.1 δ u.2}

def channel (ζ : ℝ) (π : Policy) (q : Query) := ζ+(1-2*ζ)*(π q : ℝ)

theorem channel_unit {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy) (q : Query) :
    channel ζ π q ∈ Icc (0:ℝ) 1 := by
  have hb : 0 ≤ 1-2*ζ := by linarith [hz.2]
  unfold channel
  exact ⟨add_nonneg hz.1 (mul_nonneg hb (π q).property.1),
    by linarith [mul_le_of_le_one_right hb (π q).property.2,hz.1]⟩

/-- Integrate any test on the full private script and reversed response history.
The displayed two weights are the conditional Bernoulli probabilities at that node. -/
def play (ζ : ℝ) (π : Policy) (f : Hist → Script → ℝ) : ℕ → Hist → Script → ℝ
  | 0,h,a => f h a
  | n+1,h,a =>
    (1-channel ζ π (a.1 h))*play ζ π f n (false::h) a +
    channel ζ π (a.1 h)*play ζ π f n (true::h) a

def residual (θ : ℝ) (h : Hist) (a : Script) : ℝ := |(a.2 h:ℝ)-θ|

def expected (N : ℕ) (ζ : ℝ) (ν : Strategy) (π : Policy) (θ : ℝ) : ℝ :=
  ∫ a, play ζ π (residual θ) N [] a ∂ν.val

theorem response_measurable (π : Policy) (ζ : ℝ) (h : Hist) :
    Measurable (fun a : Script => channel ζ π (a.1 h)) :=
  (measurable_of_countable (channel ζ π)).comp ((measurable_pi_apply h).comp measurable_fst)

theorem play_measurable (π : Policy) (ζ : ℝ) {f : Hist → Script → ℝ}
    (hf : ∀ h, Measurable (f h)) (N : ℕ) (h : Hist) : Measurable (play ζ π f N h) := by
  induction N generalizing h with
  | zero => exact hf h
  | succ n ih =>
    have he := response_measurable π ζ h
    exact ((measurable_const.sub he).mul (ih (false::h))).add (he.mul (ih (true::h)))

theorem play_const (π : Policy) (ζ r : ℝ) (N : ℕ) (h : Hist) (a : Script) :
    play ζ π (fun _ _ => r) N h a = r := by
  induction N generalizing h with
  | zero => rfl
  | succ n ih => rw [play,ih,ih]; ring

theorem play_add (π : Policy) (ζ : ℝ) (f g : Hist → Script → ℝ) (N : ℕ) (h : Hist) (a : Script) :
    play ζ π (fun t x => f t x + g t x) N h a = play ζ π f N h a + play ζ π g N h a := by
  induction N generalizing h with
  | zero => rfl
  | succ n ih => simp only [play,ih]; ring

theorem play_mono {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy)
    {f g : Hist → Script → ℝ} (a : Script) (hf : ∀ h, f h a ≤ g h a) (N : ℕ) (h : Hist) :
    play ζ π f N h a ≤ play ζ π g N h a := by
  induction N generalizing h with
  | zero => exact hf h
  | succ n ih =>
    obtain ⟨hl,hu⟩ := channel_unit hz π (a.1 h)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (false::h)) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (ih (true::h)) hl)

theorem table_legal {θ : ℝ} (ht : θ ∈ window) : θ ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem residual_measurable (θ : ℝ) (h : Hist) : Measurable (residual θ h) :=
  continuous_abs.measurable.comp (((measurable_pi_apply h).comp (measurable_snd : Measurable (@Prod.snd
    (Hist → Query) (Hist → Coin)))).subtype_val.sub (measurable_const (a:=θ)))

theorem play_unit {θ ζ : ℝ} (ht : θ ∈ window) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (π : Policy) (N : ℕ) (a : Script) : play ζ π (residual θ) N [] a ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := table_legal ht
  constructor
  · rw [← play_const π ζ 0 N [] a]
    apply play_mono hz
    exact fun _ => abs_nonneg _
  · rw [← play_const π ζ 1 N [] a]
    apply play_mono hz
    intro h
    exact abs_le.mpr ⟨by linarith [(a.2 h).property.1],by linarith [(a.2 h).property.2]⟩

theorem play_integrable {θ ζ : ℝ} (ht : θ ∈ window) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (ν : Strategy) (π : Policy) (N : ℕ) : Integrable (play ζ π (residual θ) N []) ν.val := by
  letI := ν.property
  refine (integrable_const (1:ℝ)).mono'
    (play_measurable π ζ (residual_measurable θ) N []).aestronglyMeasurable ?_
  filter_upwards with a
  obtain ⟨hl,hu⟩ := play_unit ht hz π N a
  rwa [Real.norm_eq_abs,abs_of_nonneg hl]

theorem expected_unit {θ ζ : ℝ} (ht : θ ∈ window) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (ν : Strategy) (π : Policy) (N : ℕ) : expected N ζ ν π θ ∈ Icc (0:ℝ) 1 := by
  letI := ν.property
  constructor
  · exact integral_nonneg fun a => (play_unit ht hz π N a).1
  · simpa [expected] using integral_mono (play_integrable ht hz ν π N)
      (integrable_const (1:ℝ)) (fun a => (play_unit ht hz π N a).2)

/-- Every test of the script and its complete history has the same expectation
when the two worlds use the same precommitted family. -/
def experiment {δ : ℝ} (N : ℕ) (ζ : ℝ) (ν : Strategy) (u : World δ)
    (f : Hist → Script → ℝ) := ∫ a, play ζ u.val.2 f N [] a ∂ν.val

theorem indistinguishable (N : ℕ) (ζ : ℝ) (ν : Strategy) :
    ∃ u v : World (1/8), u.val.1 = 3/8 ∧ v.val.1 = 5/8 ∧
      experiment N ζ ν u = experiment N ζ ν v := by
  obtain ⟨π,h⟩ := commonFamily
  have hl : (3/8:ℝ) ∈ window := by norm_num [window]
  have hu : (5/8:ℝ) ∈ window := by norm_num [window]
  exact ⟨⟨(3/8,π),hl,h _ hl⟩,⟨(5/8,π),hu,h _ hu⟩,rfl,rfl,rfl⟩

theorem endpoint_expected {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (ν : Strategy)
    (π : Policy) (N : ℕ) :
    (1:ℝ)/4 ≤ expected N ζ ν π (3/8) + expected N ζ ν π (5/8) := by
  letI := ν.property
  have hl : (3/8:ℝ) ∈ window := by norm_num [window]
  have hu : (5/8:ℝ) ∈ window := by norm_num [window]
  unfold expected
  rw [← integral_add (play_integrable hl hz ν π N) (play_integrable hu hz ν π N)]
  have h (a : Script) : 1/4 ≤ play ζ π (residual (3/8)) N [] a +
      play ζ π (residual (5/8)) N [] a := by
    rw [← play_add,← play_const π ζ (1/4) N [] a]
    apply play_mono hz
    intro t
    unfold residual
    linarith [le_abs_self ((a.2 t:ℝ) - 3/8),neg_le_abs ((a.2 t:ℝ)-5/8)]
  simpa using integral_mono (integrable_const ((1:ℝ)/4))
    ((play_integrable hl hz ν π N).add (play_integrable hu hz ν π N)) h

#print axioms endpoint_expected
#print axioms indistinguishable

end
end MAIS.O2.Example
