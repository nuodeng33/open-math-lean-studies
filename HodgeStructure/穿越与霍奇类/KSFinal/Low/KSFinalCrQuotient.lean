import KSFinalCrTarget
import Mathlib.LinearAlgebra.Quotient.Basic

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


def alternating (N : Type) : Submodule ℚ (Four N) where
  carrier := {p | Alt p}
  zero_mem' := by
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp
  add_mem' := by
    intro p q hp hq
    change Alt p at hp
    change Alt q at hq
    refine ⟨?_,?_,?_,?_⟩ <;> intro i j k l <;> simp only [Pi.add_apply]
    · rw [hp.first i j k l,hq.first i j k l,neg_add]
    · rw [hp.last i j k l,hq.last i j k l,neg_add]
    · rw [hp.flip i j k l,hq.flip i j k l]
    · rw [hp.middle i j k l,hq.middle i j k l,neg_add]
  smul_mem' := by
    intro a p hp
    change Alt p at hp
    refine ⟨?_,?_,?_,?_⟩ <;> intro i j k l <;> simp only [Pi.smul_apply]
    · rw [hp.first i j k l,smul_neg]
    · rw [hp.last i j k l,smul_neg]
    · rw [hp.flip i j k l]
    · rw [hp.middle i j k l,smul_neg]

omit [Fintype N] [DecidableEq N] in
theorem alt_alternating (p : Four N) : alt p∈alternating N := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i j k l <;>
    simp only [alt_val,symPair,antisym] <;> abel

def sourceSpace := (products C hc H).comap (alternating N).subtype

def lowerMap : Op N →ₗ[ℚ] alternating N :=
  (unpack C).codRestrict (alternating N)
    (fun M => (alternating N).smul_mem _ (alt_alternating (kernel C M)))

def raiseMap : (alternating N) →ₗ[ℚ] Op N :=
  (readMap C hc).comp (alternating N).subtype

def encode : ((alternating N) ⧸ sourceSpace C hc H) →ₗ[ℚ]
    (Op N ⧸ (free C hc H).toSubmodule) :=
  (sourceSpace C hc H).mapQ (free C hc H).toSubmodule (raiseMap C hc)
    (fun _ hp => product_free C hc H hp)

def decode (hρ : invariant C hc H) :
    (Op N ⧸ (free C hc H).toSubmodule) →ₗ[ℚ] ((alternating N) ⧸ sourceSpace C hc H) :=
  (free C hc H).toSubmodule.mapQ (sourceSpace C hc H) (lowerMap C)
    (fun _ h => image_free C hc H hρ h)

theorem splitting (hρ : invariant C hc H) :
    Function.LeftInverse (decode C hc H hρ) (encode C hc H) := by
  intro a
  obtain ⟨p,rfl⟩ := (sourceSpace C hc H).mkQ_surjective a
  change (sourceSpace C hc H).mkQ (lowerMap C (raiseMap C hc p)) =
    (sourceSpace C hc H).mkQ p
  apply congrArg (sourceSpace C hc H).mkQ
  apply Subtype.ext
  exact retraction C hc p.property

theorem preserves_independence (hρ : invariant C hc H) {J : Type}
    (t : J → ((alternating N) ⧸ sourceSpace C hc H)) :
    LinearIndependent ℚ (encode C hc H ∘ t) ↔ LinearIndependent ℚ t := by
  exact ⟨LinearIndependent.of_comp (encode C hc H),
    fun h => h.map' _ (LinearMap.ker_eq_bot.mpr (splitting C hc H hρ).injective)⟩

end Criterion
end
end KSFinal
