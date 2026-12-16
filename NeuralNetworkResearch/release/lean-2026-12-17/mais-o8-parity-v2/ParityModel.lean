import NoTies
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! MAIS-O8 Parity (v1), §1 & §5, on the full four-coordinate Gaussian.
    The phase-limit transfer has the a.e. stabilization hypothesis explicit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace MAIS.CoinLine.Parity
open Mixed

abbrev State := Net 1
def L : ℕ := 827
def eps : ℝ := 255499169 / 1017554298
def variance (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
abbrev law (σ : ℝ) := initial 1 (variance σ)
def Z (η : ℝ) (n : ℕ) (S : State) := evolve L eps η S n
def hit (η : ℝ) (n : ℕ) : Set State := {S | 0 < f (Z η n S) (probe L)}
def q (η σ : ℝ) (n : ℕ) := (law σ).real (hit η n)

theorem input : L = 827 ∧ eps = 255499169 / 1017554298 ∧
    0 < eps ∧ eps < 1 ∧ probe L = (414, 0) := by
  norm_num [L, eps, probe]

theorem hit_iff (η : ℝ) (n : ℕ) (S : State) :
    S ∈ hit η n ↔ 0 < (Z η n S 0).1 ∧ 0 < gate (Z η n S 0).2 (probe L) := by
  let a := (Z η n S 0).1
  let g := gate (Z η n S 0).2 (probe L)
  change 0 < f (Z η n S) (probe L) ↔ _
  rw [f, Fin.sum_univ_one]
  change 0 < a * max g 0 ↔ 0 < a ∧ 0 < g
  rcases le_or_gt g 0 with h|h
  · simp [max_eq_right h, not_lt.mpr h]
  · rw [max_eq_left h.le, mul_pos_iff_of_pos_right h, and_iff_left h]

theorem measurable_hit (η : ℝ) (n : ℕ) : MeasurableSet (hit η n) :=
  measurableSet_lt measurable_const ((measurable_f 1 (probe L)).comp (evolve_m 1 L eps η n))

theorem variance_ne {σ : ℝ} (hσ : 0 < σ) : variance σ ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)

theorem ac {σ : ℝ} (hσ : 0 < σ) : law σ ≪ volume :=
  initial_ac 1 (variance_ne hσ)

theorem finite_reset (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (law σ).map (Z η n) ≪ volume :=
  mixed_ac L eps η (ac hσ) n

theorem avoid_finite_ties (η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ S ∂law σ, ∀ n : ℕ, (∀ i : Datum L, clean (Z η n S) (x i)) ∧
      clean (Z η n S) (probe L) := by
  filter_upwards [finite_no_ties 1 L eps η (variance_ne hσ)] with S h
  exact fun n => (h n).2.2

def phase (η : ℝ) (δ : ℕ) : Set State :=
  {S | ∀ᶠ k : ℕ in atTop, S ∈ hit η (2*k + δ)}

theorem phase_m (η : ℝ) (δ : ℕ) : MeasurableSet (phase η δ) := by
  have e : phase η δ = ⋃ k : ℕ, ⋂ n ≥ k, hit η (2*n + δ) := by
    ext S
    simp [phase, eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurable_hit η (2*n+δ)

def settles (η : ℝ) (δ : ℕ) : Prop :=
  ∀ᵐ S : State ∂volume, (∀ᶠ k : ℕ in atTop, S ∈ hit η (2*k+δ)) ∨
                         (∀ᶠ k : ℕ in atTop, S ∉ hit η (2*k+δ))

theorem measure_limit {A : ℕ → Set State} {B : Set State} (μ : Measure State)
    [IsFiniteMeasure μ] (hA : ∀ k, MeasurableSet (A k)) (hB : MeasurableSet B)
    (h : ∀ᵐ S ∂μ, ∀ᶠ k in atTop, S ∈ A k ↔ S ∈ B) :
    Tendsto (fun k => μ.real (A k)) atTop (𝓝 (μ.real B)) := by
  have t := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k => (A k).indicator (1 : State → ℝ))
    (f := B.indicator (1 : State → ℝ)) (fun _ => 1)
    (fun k => (measurable_one.indicator (hA k)).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun k => Eventually.of_forall fun S => by
      by_cases hs : S ∈ A k <;> simp [hs]) (by
      filter_upwards [h] with S hs
      apply tendsto_const_nhds.congr'
      filter_upwards [hs] with k hk
      by_cases hb : S ∈ B
      · simp [hb, hk.mpr hb]
      · simp [hb, mt hk.mp hb])
  simpa only [integral_indicator_one (hA _), integral_indicator_one hB] using t

theorem parity_limit (η : ℝ) (δ : ℕ) {σ : ℝ} (hσ : 0 < σ) (h : settles η δ) :
    Tendsto (fun k : ℕ => q η σ (2*k+δ)) atTop (𝓝 ((law σ).real (phase η δ))) := by
  apply measure_limit _ (fun k => measurable_hit η (2*k+δ)) (phase_m η δ)
  filter_upwards [h.filter_mono (ac hσ).ae_le] with S hs
  rcases hs with hp|hn
  · exact hp.mono fun _ h => iff_of_true h hp
  · have hnp : S ∉ phase η δ := by
      intro h
      obtain ⟨_,a,b⟩ := (hn.and h).exists
      exact a b
    exact hn.mono fun _ h => iff_of_false h hnp

def plus (η : ℝ) := phase η 0 \ phase η 1
def minus (η : ℝ) := phase η 1 \ phase η 0

theorem phase_diff (η σ : ℝ) :
    (law σ).real (phase η 0) - (law σ).real (phase η 1) =
    (law σ).real (plus η) - (law σ).real (minus η) := by
  have h := measureReal_inter_add_diff (μ := law σ) (s := phase η 0) (phase_m η 1)
  have k := measureReal_inter_add_diff (μ := law σ) (s := phase η 1) (phase_m η 0)
  rw [inter_comm] at k
  unfold plus minus
  linarith

end MAIS.CoinLine.Parity
