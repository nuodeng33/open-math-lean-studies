module

public import ProjectiveSections.Ground

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {A R : Subring K} {I : Ideal R} {B : ValuationSubring K}

lemma dominate (Q : Ideal A) [Q.IsPrime] :
    ∃ B : ValuationSubring K, A ≤ B.toSubring ∧
      ∀ a : A, (a:K) ∈ B.nonunits ↔ a ∈ Q := by
  let P := LocalSubring.ofPrime A Q
  obtain ⟨O,hO⟩ := P.exists_le_valuationSubring
  refine ⟨O,(LocalSubring.le_ofPrime A Q).trans hO.1,?_⟩
  intro a
  have eq : Ideal.comap (Subring.inclusion hO.1) (maximalIdeal O) = maximalIdeal P.toSubring :=
    ((local_hom_tfae _).out 1 5).mp hO.2
  rw [←IsLocalization.AtPrime.to_map_mem_maximal_iff P.toSubring Q a,←eq]
  exact ValuationSubring.coe_mem_nonunits_iff
    (a := Subring.inclusion hO.1 (algebraMap A P.toSubring a))

def reduceAt (into : A ≤ B.toSubring) : A →+* ResidueField B :=
  (residue B).comp (Subring.inclusion into)

lemma reduce_zero (into : A ≤ B.toSubring) (a : A) :
    reduceAt into a = 0 ↔ (a:K) ∈ B.nonunits := by
  rw [reduceAt,RingHom.comp_apply,residue_eq_zero_iff]
  exact ValuationSubring.coe_mem_nonunits_iff.symm

def constants (h : Extension R I B) : (R ⧸ I) →+* ResidueField B :=
  Ideal.Quotient.lift I (reduceAt h.base)
    (fun x hx => (reduce_zero h.base x).mpr (h.vanish x hx))

lemma constants_mk (h : Extension R I B) (r : R) :
    constants h (Ideal.Quotient.mk I r) = reduceAt h.base r := rfl

lemma constants_inj [I.IsMaximal] (h : Extension R I B) :
    Function.Injective (constants h) := by
  let := Ideal.Quotient.field I
  exact (constants h).injective

end
end MultiplicationBudget.ProjectiveSections
