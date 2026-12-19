module

public import RankFit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

open Sparse
open scoped Sparse
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

def active (ω : Sample m) : Code m := fun i => if i ∈ ω.1 then ω.2 i else 0
def mean (π : Measure (Finset (Fin m))) (ν : Measure ℝ) (i : Fin m) :=
  π.real {S | i ∈ S} * ∫ x, x ∂ν
def budget (π : Measure (Finset (Fin m))) (ν : Measure ℝ) := ∑ i, mean π ν i

theorem signal_eq (V : Dict (Ambient n) m) (ω : Sample m) : signal V ω = fit V (active ω) := by
  simp only [signal,fit,active,ite_smul,zero_smul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem active_pos (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) : ∀ᵐ ω ∂joint π ν, 0 ≤ active ω := by
  have h : ∀ᵐ ω ∂joint π ν, ∀ i, 0 ≤ ω.2 i := by
    apply ae_all_iff.mpr
    intro i
    have hp : MeasurePreserving (fun ω : Sample m => ω.2 i) (joint π ν) ν :=
      (measurePreserving_eval (fun _ : Fin m => ν) i).comp measurePreserving_snd
    apply ae_of_ae_map hp.measurable.aemeasurable (p:=fun x => 0 ≤ x)
    rw [hp.map_eq]; exact hν
  filter_upwards [h] with ω hω
  intro i
  simp only [active,Pi.zero_apply]
  split <;> [exact hω i; exact le_rfl]

theorem active_int (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π]
    (hν : Integrable (fun x => x^2) ν) (i : Fin m) :
    Integrable (fun ω => active ω i) (joint π ν) := by
  have hx : Integrable (fun x => x) ν := by
    refine ((integrable_const 1).add hν).mono' measurable_id'.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖x‖ ≤ 1+x^2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1/2)],by nlinarith [sq_nonneg (x-1/2)]⟩
  have hp : MeasurePreserving (fun ω : Sample m => ω.2 i) (joint π ν) ν :=
    (measurePreserving_eval (fun _ : Fin m => ν) i).comp measurePreserving_snd
  have hi : Integrable (fun ω => ω.2 i) (joint π ν) :=
    (hp.integrable_comp hx.aestronglyMeasurable).mpr hx
  have hm : MeasurableSet {ω : Sample m | i ∈ ω.1} :=
    measurable_fst (Set.toFinite {S : Finset (Fin m) | i ∈ S}).measurableSet
  convert hi.indicator hm using 1
  funext ω
  by_cases h : i ∈ ω.1 <;> simp [active,Set.indicator,h]

theorem active_mean (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin m) :
    ∫ ω, active ω i ∂joint π ν = mean π ν i := by
  have he : (fun ω : Sample m => active ω i) = fun ω =>
      {S : Finset (Fin m) | i ∈ S}.indicator (fun _ => (1:ℝ)) ω.1 * ω.2 i := by
    funext ω
    by_cases h : i ∈ ω.1 <;> simp [active,Set.indicator,h]
  have hs := measurePreserving_eval (fun _ : Fin m => ν) i
  rw [he,joint,integral_prod_mul _ (fun z : Code m => z i),integral_indicator_const _ (Set.toFinite _).measurableSet,
    smul_eq_mul,mul_one,mean]
  congr 1
  have h := integral_map (μ:=Measure.pi fun _ : Fin m => ν) hs.measurable.aemeasurable (f:=fun x : ℝ => x) measurable_id'.aestronglyMeasurable
  rw [hs.map_eq] at h
  exact h.symm

theorem mass_int (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π]
    (hν : Integrable (fun x => x^2) ν) :
    Integrable (fun ω => mass (active ω)) (joint π ν) ∧
    (∫ ω, mass (active ω) ∂joint π ν) = budget π ν := by
  unfold mass
  refine ⟨integrable_finsetSum _ (fun i _ => active_int π hν i),?_⟩
  rw [integral_finsetSum _ (fun i _ => active_int π hν i)]
  simp only [active_mean, budget]

theorem column_int (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π]
    (hν : Integrable (fun x => x^2) ν) (C : Fin m → Code m) :
    Integrable (fun ω => mass (mul C (active ω))) (joint π ν) ∧
    (∫ ω, mass (mul C (active ω)) ∂joint π ν) = ∑ i, mean π ν i * mass (C i) := by
  simp_rw [composition]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun ω => active ω i * mass (C i))
      (joint π ν) := (active_int π hν i).mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_mul_const,active_mean]

end Rank
end Dictionary
