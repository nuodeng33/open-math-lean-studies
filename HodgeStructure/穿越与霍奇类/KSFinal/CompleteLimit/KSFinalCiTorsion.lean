import KSFinalCiFinite

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)

/-- A split integral vanishing lattice; the quotient has trivial action. -/
structure Ambient where
  sectionV : V →+ R.van
  left : ∀ v : R.van, sectionV v.val = v
  trivial : ∀ (g : G) (v : V), g • v - v ∈ R.van

variable {I : Type*}

def SmallOrbit (χ : I → M →+ ℤ) (f : V →+ M) (G : Type*) [Group G]
    [DistribMulAction G V] : Prop := ∀ i, (orbit G ((χ i).comp f)).Finite

theorem finite_iff (a : R.Ambient) (Q : AddSubgroup M) (f : V →+ M)
    (χ : I → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) ↔ z ∈ Q) :
    SmallOrbit χ f G ↔ ∀ v ∈ R.van, f v ∈ Q := by
  refine ⟨R.residual Q f χ (fun z ↦ (sep z).mp), ?_⟩
  intro hf i
  refine (Set.finite_singleton ((χ i).comp f)).subset ?_
  rintro _ ⟨g,rfl⟩
  apply Set.mem_singleton_iff.mpr
  ext v
  have he := (sep _).mpr (hf _ (a.trivial g v)) i
  rw [map_sub, map_sub] at he
  exact sub_eq_zero.mp he

/-- Any assignment in the residual subgroup extends to a class with
a finite orbit under every integral test. -/
theorem extend (a : R.Ambient) (Q : AddSubgroup M)
    (χ : I → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) ↔ z ∈ Q)
    (f : R.van →+ Q) :
    ∃ F : V →+ M, SmallOrbit χ F G ∧ ∀ v : R.van, F v.val = (f v).val := by
  refine ⟨Q.subtype.comp (f.comp a.sectionV), ?_, ?_⟩
  · rw [R.finite_iff a Q _ χ sep]
    intro v _
    exact (f (a.sectionV v)).property
  · intro v
    simp [a.left]

/-- Nonzero residual data are detected outside the zero-support image
by an actual translate of the isotropic torus. -/
theorem residual_separation (a : R.Ambient) (Q : AddSubgroup M)
    (χ : I → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) ↔ z ∈ Q)
    (f : R.van →+ Q) (hf : f ≠ 0) :
    ∃ F : V →+ M, SmallOrbit χ F G ∧
      (∀ v : R.van, F v.val = (f v).val) ∧ ∃ g : G, F (g • R.torus) ≠ 0 := by
  obtain ⟨F,hF,hv⟩ := R.extend a Q χ sep f
  refine ⟨F,hF,hv,?_⟩
  by_contra! h
  apply hf
  ext v
  exact (hv v).symm.trans (R.vanishing F h _ v.property)

end Pair

end CompleteLimit
end KSFinal
