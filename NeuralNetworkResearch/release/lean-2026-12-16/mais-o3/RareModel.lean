import RareMissing
import SupportModel
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}



namespace Sparse

theorem ones_law (V : Dict (Ambient n) m) (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π] :
    law V π (Measure.dirac 1) = π.map (fun S => ∑ i ∈ S, (V i : Ambient n)) := by
  let M := joint π (Measure.dirac 1)
  let f (S : Finset (Fin m)) := ∑ i ∈ S, (V i : Ambient n)
  have hx (i : Fin m) : ∀ᵐ ω ∂M, ω.2 i = 1 := by
    have hp : MeasurePreserving (fun ω : Sample m => ω.2 i) M (Measure.dirac 1) :=
      (measurePreserving_eval (fun _ : Fin m => Measure.dirac 1) i).comp measurePreserving_snd
    have hh : ∀ᵐ x ∂M.map (fun ω : Sample m => ω.2 i), x = 1 := by rw [hp.map_eq]; simp
    exact ae_of_ae_map hp.measurable.aemeasurable hh
  have he : signal V =ᵐ[M] f ∘ Prod.fst := by
    filter_upwards [ae_all_iff.mpr hx] with ω h
    simp [signal,Function.comp_def,f,h]
  change M.map (signal V) = π.map f
  rw [Measure.map_congr he,← Measure.map_map (measurable_of_countable f) measurable_fst]
  have hfst : M.map Prod.fst = π := measurePreserving_fst.map_eq
  rw [hfst]

end Sparse

namespace Rare
open scoped Sparse
variable {t l : ℕ}

def supportNum (x : Event t l) := (support x).map pos.toEmbedding

theorem support_count (x : Event t l) : (supportNum x).card ≤ l+1 := by
  rw [supportNum,Finset.card_map]
  exact size_bound x

theorem original (ht : 2 ≤ t) (hl : 1 ≤ l) :
    noisy (Sparse.law (truth t l) ((distribution t l).map supportNum) (Measure.dirac 1)) 0 =
      law t l := by
  letI := probability ht hl
  letI : IsProbabilityMeasure ((distribution t l).map supportNum) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  rw [noisy_zero,Sparse.ones_law,Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  unfold law
  congr 1
  funext x
  change (∑ i ∈ (support x).map pos.toEmbedding, (truth t l i : Space t l)) = _
  rw [Finset.sum_map]
  simp [at_pos,datum]

#print axioms original
end Rare
end Dictionary
