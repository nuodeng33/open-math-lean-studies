module

public import StructureCompetition.TranslatedMatrices.Normalized

/-! The moving interpolation system tends entrywise to the identity matrix. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n}

def cardinal (i : Index W) : Vec n :=
  (cutoff ((pivots W).erase i.val) i.val)⁻¹ • cutoff ((pivots W).erase i.val)

lemma cardinal_entry (i j : Index W) : cardinal j i.val = if i = j then 1 else 0 := by
  rw [cardinal,Pi.smul_apply,smul_eq_mul]
  split
  next he =>
    subst i
    exact inv_mul_cancel₀ (cutoff_ne (Finset.notMem_erase _ _))
  next he =>
    have hh : i.val ∈ (pivots W).erase j.val :=
      Finset.mem_erase.mpr ⟨fun h => he (Subtype.ext h),i.property⟩
    rw [cutoff_zero hh,mul_zero]

lemma cardinal_mem (i : Index W) : cardinal i ∈ bands n (finrank ℝ W - 1) := by
  have h := cutoff_mem ((pivots W).erase i.val)
  rw [Finset.card_erase_of_mem i.property,pivot_card] at h
  exact Submodule.smul_mem _ _ h

abbrev Table (W : Space n) := Matrix (Index W) (Index W) ℝ

def system (W : Space n) (t : ℝ) : Table W :=
  Matrix.of fun i j => normalized t i (cardinal j)

theorem system_limit (W : Space n) : Tendsto (system W) atTop (𝓝 1) := by
  change Tendsto (fun t i j => system W t i j) atTop (𝓝 fun i j => (1 : Table W) i j)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  change Tendsto (fun t => normalized t i (cardinal j)) atTop (𝓝 ((1 : Table W) i j))
  rw [Matrix.one_apply,← cardinal_entry]
  exact normalized_limit _ _

theorem system_unit (W : Space n) : ∀ᶠ t in atTop, IsUnit (system W t).det := by
  have hc : Continuous (fun M : Table W => M.det) := continuous_id.matrix_det
  have hh := hc.continuousAt.tendsto.comp (system_limit W)
  change Tendsto (fun t => (system W t).det) atTop (𝓝 (1 : Table W).det) at hh
  rw [Matrix.det_one] at hh
  exact (hh.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h => isUnit_iff_ne_zero.mpr h.ne'

theorem inverse_limit (W : Space n) :
    Tendsto (fun t => (system W t)⁻¹) atTop (𝓝 1) := by
  have hh := continuousAt_matrix_inv (1 : Table W) (by
    rw [Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero)
  simpa [Function.comp_def] using hh.tendsto.comp (system_limit W)

theorem solve {r : ℝ → Index W → ℝ} {a : Index W → ℝ} (hr : Tendsto r atTop (𝓝 a)) :
    ∃ c : ℝ → Index W → ℝ, Tendsto c atTop (𝓝 a) ∧
      ∀ᶠ t in atTop, system W t *ᵥ c t = r t := by
  refine ⟨fun t => (system W t)⁻¹ *ᵥ r t,?_,?_⟩
  · have h : Continuous (fun z : Table W × (Index W → ℝ) => z.1 *ᵥ z.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    simpa [Function.comp_def] using h.continuousAt.tendsto.comp ((inverse_limit W).prodMk_nhds hr)
  filter_upwards [system_unit W] with t ht
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ht,Matrix.one_mulVec]

end

end StructureCompetition.TranslatedMatrices
