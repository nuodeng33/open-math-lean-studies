module

public import StructureCompetition.MomentComparison.SemiCone

/-! Projection of feasible decompositions and universal tests on a prescribed set. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {A : Family E F} {T : Set F}

lemma semi_good_data {p : U → F} {ε C : U → ℝ}
    (ha : Semi (fun z => z ∈ A)) (hp : PMap p) (he : IsPoly ε) (hc : IsPoly C) :
    Semi (fun u => goodData A (p u) (ε u) (C u)) := by
  have hm : Semi (fun z : U × Triple F => z.2 ∈ dataCone A) :=
    (semi_dataCone ha).preimage PMap.snd
  have hn : Semi (fun z : U × Triple F =>
      nuclear (atom (p z.1)-z.2.1) < ε z.1 - z.2.2.1) :=
    semi_nuclear_lt ((poly_atom.comp (hp.comp PMap.fst)).sub (PMap.fst.comp PMap.snd))
      ((he.comp PMap.fst).sub (PMap.fst.comp (PMap.snd.comp PMap.snd)).scalar)
  have hb : Semi (fun z : U × Triple F => z.2.2.2 ≤ C z.1) :=
    (PMap.snd.comp (PMap.snd.comp PMap.snd)).scalar.le (hc.comp PMap.fst)
  exact (hm.and (hn.and hb)).exists_vector.congr (by simp only [goodData,lt_sub_iff_add_lt,implies_true])

theorem semi_tests (ha : Semi (fun z => z ∈ A)) (ht : Semi (fun p => p ∈ T)) :
    Semi (fun z : ℝ × ℝ => Tests A T z.1 z.2) := by
  have h : Semi (fun z : (ℝ × ℝ) × F => z.2 ∈ T → goodData A z.2 z.1.1 z.1.2) :=
    (ht.preimage PMap.snd).imp
      (semi_good_data ha PMap.snd (PMap.fst.comp PMap.fst).scalar (PMap.snd.comp PMap.fst).scalar)
  exact h.forall_vector

theorem Generates.envelope (h : Generates A T) (ht : T ⊆ sphere 0 1)
    (ha : Semi (fun z => z ∈ A)) (hs : Semi (fun p => p ∈ T)) :
    ∃ (C : ℝ) (a : ℕ), Envelope A T C a := by
  refine Semi.power_bound (P := Tests A T) (semi_tests ha hs)
    (fun he hc hh => hh.mono he hc) ?_
  intro ε he
  obtain ⟨C,_,hC⟩ := h.uniform_on ht he
  exact ⟨C,hC⟩

end

end StructureCompetition.MomentComparison
