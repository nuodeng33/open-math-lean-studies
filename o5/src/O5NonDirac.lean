module

public import O5OffProbability
public import O5Persistent

@[expose] public section

/-! O5 §3: a strictly positive-mass nonempty-key basin. The exact
closed-form density lower bound in the PDF is separate. -/
open Set Filter Topology Real MeasureTheory MAIS.Decay
  MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow
  MAIS.SelectionNonzeroLimit MAIS.SelectionSupport MAIS.SelectionPositiveBarrier
  MAIS.SelectionGaussianSupport MAIS.SelectionAllOff MAIS.SelectionLaw
open scoped NNReal ENNReal
namespace MAIS.SelectionNonDirac
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

def κ (G : Type*) [Fintype G] : ℝ :=
    2 * ((Fintype.card G : ℝ)-1) / ((Fintype.card G : ℝ)^3*(2*Fintype.card G+1))

theorem κ_pos (G : Type*) [Fintype G] [Nontrivial G] : 0 < κ G := by
  have hg : (1:ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  unfold κ
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hg)) (by positivity)

variable [Nonempty I] [Nontrivial G]

def basin (a : ℝ) : Set (Seed I G) :=
  {s | objective a (init s) < objective a (0 : Params I G)}

omit [Nonempty I] [Nontrivial G] in
theorem basin_open (a : ℝ) : IsOpen (basin (I:=I) (G:=G) a) := by
  have h : Continuous (init : Seed I G → Params I G) := by
    unfold init
    fun_prop
  exact isOpen_lt ((continuous_objective a).comp h) continuous_const

theorem basin_ne {a : ℝ} (ha : a < κ G) : (basin (I:=I) (G:=G) a).Nonempty := by
  classical
  have hg : 0 < (Fintype.card G : ℝ) := by positivity
  have h₀ : a * parameterSqNorm (spikeInput : G → ℝ) spikeInput spikeOutput <
      correlation (spikeInput : G → ℝ) spikeInput spikeOutput := by
    rw [relu_spike_parameterSqNorm,relu_spike_correlation]
    have he : κ G * (2 * Fintype.card G + 1) =
        2 * (1 - 1 / (Fintype.card G : ℝ)) / (Fintype.card G : ℝ)^2 := by
      unfold κ
      field_simp
    rw [← he]
    exact mul_lt_mul_of_pos_right ha (by positivity)
  have h : ¬ ∀ u v w : I → G → ℝ, decayObjective (G := G) (ι := I) a 0 0 0 ≤
        decayObjective a u v w := fun H => (not_le_of_gt h₀)
          ((decayObjective_zero_minimum_iff_single (rate:=a)).mp H spikeInput spikeInput spikeOutput)
  push_neg at h
  obtain ⟨u,v,w,hw⟩ := h
  let s : Seed I G := fun ⟨j,i,g⟩ => if j = 0 then u i g else if j = 1 then v i g else w i g
  refine ⟨s,?_⟩
  change objective a (init s) < objective a (0 : Params I G)
  simpa [s,init,objective] using hw

theorem basin_mass {τ : ℝ≥0} (hτ : 0 < τ) {a : ℝ} (ha : a < κ G) :
    0 < law (I:=I) (G:=G) τ (basin a) := by
  exact iidGaussian_open_pos hτ (basin_open a) (basin_ne ha)

omit [Nonempty I] [Nontrivial G] in
theorem basin_gap {x : Seed I G} {a : ℝ} (hx : x ∈ basin a) (rate : ℝ) :
    0 < normSq (init x) ∧ energyGap rate (init x) ≤ rate-a := by
  change objective a (init x) < objective a 0 at hx
  have hn : 0 < normSq (init x) := by
    by_contra! h
    have h0 := norm_sq_le_normSq (init x)
    have hz : init x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (init x)])
    rw [hz] at hx
    exact lt_irrefl _ hx
  refine ⟨hn,?_⟩
  rw [energyGap,div_le_iff₀ hn]
  have map (r : ℝ) : objective r (0 : Params I G) = log (Fintype.card G : ℝ) :=
    decayObjective_zero r
  rw [map,objective,decayObjective] at hx
  rw [map]
  unfold objective decayObjective normSq
  nlinarith only [hx]

variable {J K : Type*} [Fintype J] [DecidableEq K]

/-- A positive-measure basin keeps the actual key set nonempty at **every**
finite time. The regular-character identity is an explicit finite input
rather than a claim about an unspecified representation list. -/
theorem nonempty_probability [DecidableEq G] {τ : ℝ≥0} (hτ : 0 < τ)
    (χ : J → G → ℂ) (cls : J → K) (d : J → ℕ)
    (hχ : ∀ x : G, (∑ i, (d i : ℝ) * (χ i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    {rate a ε : ℝ} (ha : 0 < a) (hr : a ≤ rate) (ha' : a < κ G)
    (he : 0 < ε) (hε : ε * (∑ i, (d i : ℝ)) < a)
    (p v : Seed I G → ℝ → Params I G)
    (htraj : ∀ x ∈ basin a, p x 0 = init x ∧ Traj rate (p x) (v x))
    {T : ℝ} (hT : 0 ≤ T) :
    0 < law τ (basin (I:=I) (G:=G) a) ∧
    law τ (basin (I:=I) (G:=G) a) ≤ law τ
      {x | keySet ε (fun q => spectralWeight cls χ (centeredLogits q)) (p x T) ≠ ∅} := by
  refine ⟨basin_mass hτ ha', measure_mono ?_⟩
  intro x hx
  obtain ⟨hinit,hf⟩ := htraj x hx
  have h := basin_gap hx rate
  rw [← hinit] at h
  obtain ⟨k,hk⟩ := persistent_keys χ cls d hχ ha hr he hε hf h.1 h.2 hT
  exact Set.nonempty_iff_ne_empty.mp ⟨k,hk.le⟩

end
end MAIS.SelectionNonDirac
#print axioms MAIS.SelectionNonDirac.basin_mass
#print axioms MAIS.SelectionNonDirac.nonempty_probability
