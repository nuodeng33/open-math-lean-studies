import KSFinalCrKernel

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


def allowed (P : Mat N) := ∃ a∈H, (adjoint C hc).ρ a=a ∧ P=C.val*a

def products : Submodule ℚ (Four N) :=
  Submodule.span ℚ {p : Four N | ∃ P Q : Mat N, allowed C hc H P ∧
    allowed C hc H Q ∧ p=blade P Q}

theorem skew_mem (hρ : invariant C hc H) (a : Mat N) (ha : a∈H) :
    allowed C hc H (skewPart (C.val*a)) := by
  let J := adjoint C hc
  refine ⟨a+J.ρ a,H.add_mem ha (hρ a ha),?_,?_⟩
  · rw [map_add,J.involutive,add_comm]
  · rw [skewPart,Matrix.transpose_mul,hc,mul_neg,sub_neg_eq_add,mul_add]
    change C.val*a + a.transpose*C.val =
      C.val*a + C.val*((C⁻¹).val*a.transpose*C.val)
    rw [← mul_assoc,Units.mul_inv_cancel_left]

theorem as_product (hρ : invariant C hc H) (a b : Mat N) (ha : a∈H) (hb : b∈H) :
    blade (skewPart (C.val*a)) (skewPart (C.val*b)) ∈ products C hc H :=
  Submodule.subset_span ⟨_,_,skew_mem _ _ _ hρ a ha,skew_mem _ _ _ hρ b hb,rfl⟩

theorem image_free (hρ : invariant C hc H) {f : Op N} (hf : f∈free C hc H) :
    unpack C f ∈ products C hc H := by
  have hm : forms C hc H ≤ (products C hc H).comap (unpack C) := by
    apply Submodule.span_le.mpr
    rintro g ⟨a,ha,b,hb,h⟩
    change unpack C g ∈ products C hc H
    rw [unpack_val]
    apply Submodule.smul_mem
    rcases h with rfl|rfl|rfl
    · rw [kernel_sandwich,alt_switch₁]
      exact (products C hc H).neg_mem (as_product C hc H hρ a b ha hb)
    · rw [kernel_reverse,alt_switch₂]
      exact (products C hc H).neg_mem (as_product C hc H hρ a b ha hb)
    · rw [kernel_collapse,alt_simple]
      exact as_product C hc H hρ b a hb ha
  exact hm (normal C hc H hρ hf)

theorem free_implies_product (hρ : invariant C hc H) {p : Four N} (ha : Alt p)
    (h : measure C hc p ∈ free C hc H) : p∈products C hc H := by
  have h' := image_free C hc H hρ h
  rwa [retraction C hc ha] at h'

theorem allowed_add {P Q : Mat N} (hp : allowed C hc H P) (hq : allowed C hc H Q) :
    allowed C hc H (P+Q) := by
  obtain ⟨a,ha,hh,rfl⟩ := hp
  obtain ⟨b,hb,hk,rfl⟩ := hq
  exact ⟨a+b,H.add_mem ha hb,by rw [map_add,hh,hk],(mul_add _ _ _).symm⟩

end Criterion
end
end KSFinal
