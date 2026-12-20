module
public import RatioLaw
@[expose] public section

/-! Exact probability of the inactive or readout-dominant baseline at the
quoted step size η=1/(512B³). This does not require a Gaussian law on any
later iterate. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

def inactive (L : ℕ) : Set Hidden := {u | off L u}

def dominant : Set Row := {q | q.1 ≠ 0 ∧ (norm₂ q.2)^2 ≤ (31/32:ℝ)*q.1^2}

def baseline (L : ℕ) : Set Row := {q | off L q.2 ∨ q ∈ dominant}

theorem inactive_m (L : ℕ) : MeasurableSet (inactive L) :=
  ((off_m L).comp (show Measurable (fun u : Hidden => ((0:ℝ),u)) by fun_prop)).setOf

theorem inactive_cone (L : ℕ) : cone (inactive L) := by
  intro c hc u
  change (∀ i : Datum L, g (c • u) i ≤ 0) ↔ ∀ i : Datum L, g u i ≤ 0
  apply forall_congr'
  intro i
  have h : g (c • u) i = c * g u i := by
    simp only [g,gate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h]
  constructor
  · intro he
    by_contra! h'
    exact he.not_gt (mul_pos hc h')
  · exact mul_nonpos_of_nonneg_of_nonpos hc.le

theorem live_nonzero {L : ℕ} {u : Hidden} (h : u ∉ inactive L) : u ≠ 0 := by
  rintro rfl
  apply h
  intro i
  simp [g,gate]

theorem dominant_iff {L : ℕ} {q : Row} (h : q.2 ∉ inactive L) :
    q ∈ dominant ↔ q.1 / norm₂ q.2 ∈ dominantRatios := by
  have hn := norm2_pos (live_nonzero h)
  change q.1 ≠ 0 ∧ norm₂ q.2 ^ 2 ≤ 31/32 * q.1^2 ↔
    1 ≤ 31/32 * (q.1 / norm₂ q.2)^2
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact and_iff_right_of_imp (fun hb he => by
    rw [he] at hb
    nlinarith)

theorem baseline_eq (L : ℕ) :
    baseline L = (univ : Set ℝ) ×ˢ inactive L ∪ ratios (inactive L)ᶜ dominantRatios := by
  ext q
  change q.2 ∈ inactive L ∨ q ∈ dominant ↔
    (q.1 ∈ univ ∧ q.2 ∈ inactive L) ∨ (q.2 ∉ inactive L ∧ q.1 / norm₂ q.2 ∈ dominantRatios)
  by_cases h : q.2 ∈ inactive L
  · simp [h]
  · simp [h,dominant_iff h]

theorem baseline_m (L : ℕ) : MeasurableSet (baseline L) := by
  rw [baseline_eq]
  exact (MeasurableSet.univ.prod (inactive_m L)).union (ratios_m (inactive_m L).compl dominant_m)

theorem baseline_measure {v : ℝ≥0} (hv : v ≠ 0) (L : ℕ) :
    (rowLaw v).real (baseline L) =
    (hiddenLaw v).real (inactive L) + (1-(hiddenLaw v).real (inactive L))*AngleCert.e := by
  have h : Disjoint ((univ : Set ℝ) ×ˢ inactive L) (ratios (inactive L)ᶜ dominantRatios) :=
    disjoint_left.mpr fun _ ha hb => hb.1 ha.2
  have hc : cone (inactive L)ᶜ := fun c h u => not_congr (inactive_cone L c h u)
  rw [baseline_eq,measureReal_union h (ratios_m (inactive_m L).compl dominant_m),
    measureReal_prod_prod,probReal_univ,one_mul,
    ratio_law hv (inactive_m L).compl hc dominant_m,radial_dominant,
    measureReal_compl (inactive_m L),probReal_univ]

#print axioms baseline_measure
end MAIS.CoinLine.Mixed.Geometry
