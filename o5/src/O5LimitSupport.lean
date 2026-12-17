module

public import O5NonDirac

@[expose] public section

/-! Limiting law consequence conditional on existence of the limiting weights.
The two trajectory events themselves are proved, not assumed. -/
open Set Filter Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionNonzeroLimit
  MAIS.SelectionAllOff MAIS.SelectionLaw MAIS.SelectionNonDirac MAIS.SelectionPositiveBarrier
  MAIS.SelectionGaussianSupport
open scoped NNReal ENNReal
namespace MAIS.SelectionNonDirac
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G] [DecidableEq G] [Nonempty I] [Nontrivial G]
variable {J K : Type*} [Fintype J] [DecidableEq K] [Finite K]

theorem conditional_nonDirac {τ : ℝ≥0} (hτ : 0 < τ)
    (χ : J → G → ℂ) (cls : J → K) (d : J → ℕ)
    (hχ : ∀ x : G, (∑ i, (d i : ℝ) * (χ i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    {rate a ε : ℝ} (ha : 0 < a) (hr : a ≤ rate) (ha' : a < κ G)
    (he : 0 < ε) (hε : ε * (∑ i, (d i : ℝ)) < a)
    (p v : Seed I G → ℝ → Params I G)
    (htraj : ∀ x, p x 0 = init x ∧ Traj rate (p x) (v x))
    {limit : Seed I G → K → ℝ}
    (hw : ∀ (t : ℕ) k, Measurable (fun x => spectralWeight cls χ (centeredLogits (p x t)) k))
    (ht : ∀ x k, Tendsto (fun t : ℕ => spectralWeight cls χ (centeredLogits (p x t)) k)
      atTop (𝓝 (limit x k)))
    (hex : ε ∉ exceptionalThresholds (SelectionAllOff.law τ) limit) :
    ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
      SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ∧
    SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ≤
      1 - SelectionAllOff.law τ (basin (I:=I) (G:=G) a) ∧
    ∀ S : Set K, SelectionLaw.law (SelectionAllOff.law τ) ε limit ≠ Measure.dirac S := by
  let μ := SelectionAllOff.law (I:=I) (G:=G) τ
  letI : IsProbabilityMeasure μ := iidGaussian_isProbabilityMeasure τ
  have hA : 0 < μ orthant := by
    rw [show μ = SelectionAllOff.law τ from rfl,orthant_mass hτ]
    exact ENNReal.pow_pos (by norm_num) _
  have hB : 0 < μ (basin a) := basin_mass hτ ha'
  have hEmpty (t : ℕ) (x : Seed I G) (hx : x ∈ orthant) :
      keySet ε (fun x => spectralWeight cls χ (centeredLogits (p x t))) x = ∅ := by
    obtain ⟨h0,hp,hv,hf,hE⟩ := htraj x
    have ho : Off (p x 0) := h0 ▸ negative_off hx
    have hC := pure_decay ho hp hf (fun u hu => hE 0 u le_rfl hu) (Nat.cast_nonneg t)
    exact off_keys hC.2 χ cls he
  have hNonempty (t : ℕ) (x : Seed I G) (hx : x ∈ basin a) :
      (keySet ε (fun x => spectralWeight cls χ (centeredLogits (p x t))) x).Nonempty := by
    obtain ⟨hi,hf⟩ := htraj x
    have h := basin_gap hx rate
    rw [← hi] at h
    obtain ⟨k,hk⟩ := persistent_keys χ cls d hχ ha hr he hε hf h.1 h.2 (Nat.cast_nonneg t)
    exact ⟨k,hk.le⟩
  have hb := limit_law_bounds_of_empty_nonempty μ hw ht hex hA hB hEmpty hNonempty
  change μ orthant ≤ _ ∧ _ at hb
  rw [show μ = SelectionAllOff.law τ from rfl,orthant_mass hτ] at hb
  exact hb

end
end MAIS.SelectionNonDirac
#print axioms MAIS.SelectionNonDirac.conditional_nonDirac
