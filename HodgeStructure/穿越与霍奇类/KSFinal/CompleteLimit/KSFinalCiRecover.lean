import KSFinalCiProjection

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)

/-- Restricting integral characters to a finite orbit under the
local rules is equivalent to being in the subgroup defining the quotient. -/
theorem exact_test {I : Type*} (a : R.Ambient) (Q : AddSubgroup M)
    (χ : I → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) ↔ z ∈ Q)
    (f : V →+ M) :
    SmallOrbit χ f G ↔ ∀ g : G, f (g • R.torus) ∈ Q :=
  (R.finite_iff a Q f χ sep).trans (R.reads f).symm

theorem exact_cost {I J : Type*} (a : R.Ambient) (Q : AddSubgroup M)
    (χ : I → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) ↔ z ∈ Q)
    (f : V →+ M) (g : J → G)
    (h : R.van = AddSubgroup.closure (Set.range fun j ↦ g j • R.sphere)) :
    SmallOrbit χ f G ↔
       (∀ j, f (g j • R.torus) ∈ Q) ∧ ∀ j, f ((g j * R.wind) • R.torus) ∈ Q := by
  constructor
  · intro hf
    have ht := (R.exact_test a Q χ sep f).mp hf
    exact ⟨fun _ ↦ ht _,fun _ ↦ ht _⟩
  · rintro ⟨ha,hb⟩
    exact (R.finite_iff a Q f χ sep).mpr (R.list_reads g h f ha hb)

/-- The abstract quotient retains the residual linear map itself. -/
theorem recover (a : R.Ambient) (Q : AddSubgroup M) (f : R.validMaps Q)
    (v : R.van) :
    ((R.quotient a Q (QuotientAddGroup.mk f)) v).val = f.val v.val := by
  rfl

end Pair

end CompleteLimit
end KSFinal
