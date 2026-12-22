module

public import StructureCompetition.MomentComparison.Entry

/-! Semialgebraicity of the full data cone, allowing the empty sum. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {A : Family E F}

lemma semi_triple_eq {Y Z : U → Triple F} (hy : PMap Y) (hz : PMap Z) :
    Semi (fun u => Y u = Z u) := by
  have h1 := semi_sym_eq (PMap.fst.comp hy) (PMap.fst.comp hz)
  have h2 := (PMap.fst.comp (PMap.snd.comp hy)).scalar.eq
    (PMap.fst.comp (PMap.snd.comp hz)).scalar
  have h3 := (PMap.snd.comp (PMap.snd.comp hy)).scalar.eq
    (PMap.snd.comp (PMap.snd.comp hz)).scalar
  exact (h1.and (h2.and h3)).congr (fun _ => by simp only [Prod.ext_iff])

theorem semi_realizes (ha : Semi (fun z => z ∈ A)) (n : ℕ) :
    Semi (fun Y => Realizes A Y n) := by
  have hz : Semi (fun z : Triple F × (Fin n → Entry E F) => ∀ i, Valid A (z.2 i)) :=
    Semi.all_finite (p := fun (i : Fin n) (z : Triple F × (Fin n → Entry E F)) => Valid A (z.2 i))
      (fun i => (semi_valid ha).preimage ((PMap.proj i).comp PMap.snd))
  have hs : PMap (fun z : Triple F × (Fin n → Entry E F) => ∑ i, contribution (z.2 i)) :=
    PMap.sum _ (z := fun (i : Fin n) (z : Triple F × (Fin n → Entry E F)) => contribution (z.2 i))
      (fun i _ => poly_contribution.comp ((PMap.proj i).comp PMap.snd))
  exact (hz.and (semi_triple_eq hs PMap.fst)).exists_vector.congr
    (fun Y => (realize_entries (A := A) (Y := Y) (n := n)).symm)

theorem semi_dataCone (ha : Semi (fun z => z ∈ A)) :
    Semi (fun Y => Y ∈ dataCone A) := by
  let d := finrank ℝ (Sym F) + 2
  have h := Semi.some_finite (p := fun i : Fin (d+1) => fun Y => Realizes A Y i.val)
    (fun i => semi_realizes ha i.val)
  refine h.congr ?_
  intro Y
  rw [representation_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hi⟩
  rintro ⟨n,hn,hi⟩
  exact ⟨⟨n,Nat.lt_succ_of_le hn⟩,hi⟩

end

end StructureCompetition.MomentComparison
