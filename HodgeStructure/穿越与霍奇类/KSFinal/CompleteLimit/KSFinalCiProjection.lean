import KSFinalCiTorsion
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)

def validMaps (Q : AddSubgroup M) : AddSubgroup (V →+ M) where
  carrier := {f | ∀ v ∈ R.van, f v ∈ Q}
  zero_mem' _ _ := Q.zero_mem
  add_mem' hf hg v hv := Q.add_mem (hf v hv) (hg v hv)
  neg_mem' hf v hv := Q.neg_mem (hf v hv)

def observe (Q : AddSubgroup M) : R.validMaps Q →+ (R.van →+ Q) where
  toFun f :=
    { toFun := fun v ↦ ⟨f.val v.val, f.property _ v.property⟩
      map_zero' := by apply Subtype.ext; exact map_zero f.val
      map_add' := by intro x y; apply Subtype.ext; exact map_add f.val x.val y.val }
  map_zero' := by ext v; rfl
  map_add' := by intro f g; ext v; rfl

lemma observe_onto (a : R.Ambient) (Q : AddSubgroup M) :
    Function.Surjective (R.observe Q) := by
  intro f
  let F : R.validMaps Q :=
    ⟨Q.subtype.comp (f.comp a.sectionV), fun v _ ↦ (f (a.sectionV v)).property⟩
  refine ⟨F,?_⟩
  ext v
  change (f (a.sectionV v.val)).val = _
  rw [a.left]

def nullMaps (Q : AddSubgroup M) : AddSubgroup (R.validMaps Q) where
  carrier := {f | ∀ g : G, f.val (g • R.torus) = 0}
  zero_mem' _ := rfl
  add_mem' hf hg g := by
    change _ + _ = (0 : M)
    rw [hf g,hg g,add_zero]
  neg_mem' hf g := by
    change -_ = (0 : M)
    rw [hf g,neg_zero]

lemma observe_kernel (Q : AddSubgroup M) : (R.observe Q).ker = R.nullMaps Q := by
  ext f
  constructor
  · intro h g
    have he : R.observe Q f = 0 := h
    have hq := DFunLike.congr_fun he ⟨g • R.torus, R.stable R.spans g⟩
    exact congrArg Subtype.val hq
  · intro h
    change R.observe Q f = 0
    ext v
    exact R.vanishing _ h _ v.property

/-- The quotient by all integral zero probes is exactly the free list
of residual values, one per basis element of the vanishing lattice. -/
noncomputable def quotient (a : R.Ambient) (Q : AddSubgroup M) :
    (R.validMaps Q ⧸ R.nullMaps Q) ≃+ (R.van →+ Q) :=
  (QuotientAddGroup.quotientAddEquivOfEq (R.observe_kernel Q).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (R.observe_onto a Q))

end Pair

end CompleteLimit
end KSFinal
