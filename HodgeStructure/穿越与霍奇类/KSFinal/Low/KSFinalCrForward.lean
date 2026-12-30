import KSFinalCrImage

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


theorem read_linear (ω η : Four N) (a : ℚ) : measure C hc (ω+a • η) = measure C hc ω + a • measure C hc η := by
  apply LinearMap.ext
  intro X
  exact measure_linear C hc X ω η a

def readMap : Four N →ₗ[ℚ] Op N where
  toFun := measure C hc
  map_add' ω η := by simpa using read_linear C hc ω η 1
  map_smul' a ω := by
    have h0 : measure C hc 0 = 0 := LinearMap.ext (Forms.measure_zero C hc)
    simpa only [h0,zero_add,RingHom.id_apply] using read_linear C hc 0 ω a

theorem read_divisor {D : Mat N} (h : allowed C hc H D) :
    measure C hc (halfWedge D) ∈ free C hc H := by
  obtain ⟨E,hE,hh,hD⟩ := h
  let A := free C hc H
  let S := (tr ℚ N).smulRight (1 : Mat N)
  let L := LinearMap.mulLeft ℚ E
  let R := LinearMap.mulRight ℚ E
  let J := adjoint C hc
  have hs : S∈A := Algebra.subset_adjoin
    (show S∈primitive C hc H from Or.inr (Or.inl rfl))
  have hl : L∈A := Algebra.subset_adjoin
    (show L∈primitive C hc H from Or.inr (Or.inr ⟨E,hE,Or.inl rfl⟩))
  have hr : R∈A := Algebra.subset_adjoin
    (show R∈primitive C hc H from Or.inr (Or.inr ⟨E,hE,Or.inr rfl⟩))
  have hj : J.ρ∈A := Algebra.subset_adjoin (show J.ρ∈primitive C hc H from Or.inl rfl)
  have hm : J.mask∈A := A.smul_mem (A.add_mem A.one_mem hj) _
  have hv : measure C hc (halfWedge D) = (L*S*L-(2:ℚ) • (R*L))*J.mask := by
    apply LinearMap.ext
    intro u
    change measure C hc (halfWedge D) u = _
    rw [measure_val,hD,mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply]
    have hu := Forms.contracted_axis C hc E (J.mask u)
      hh (J.mask_image u)
    change -((C⁻¹).val * contraction (halfWedge (C.val*E))
         (J.mask u*(C⁻¹).val)) =
      E*(tr ℚ N (E*J.mask u) • (1:Mat N)) - (2:ℚ) • (E*J.mask u*E)
    rw [mul_smul_comm,mul_one]
    exact hu
  rw [hv]
  exact A.mul_mem (A.sub_mem (A.mul_mem (A.mul_mem hl hs) hl)
    (A.smul_mem (A.mul_mem hr hl) _)) hm


theorem product_free {p : Four N} (hp : p∈products C hc H) :
    measure C hc p ∈ free C hc H := by
  have h : products C hc H ≤ (free C hc H).toSubmodule.comap (readMap C hc) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,Q,hP,hQ,rfl⟩
    change readMap C hc (blade P Q)∈free C hc H
    rw [blade,map_sub,map_sub]
    exact (free C hc H).sub_mem ((free C hc H).sub_mem
      (read_divisor _ _ _ (allowed_add _ _ _ hP hQ)) (read_divisor _ _ _ hP))
      (read_divisor _ _ _ hQ)
  exact h hp

/-- A common reduction of quartic membership, with an explicit inverse
    on all alternating four-forms. -/
theorem split_law (hρ : invariant C hc H) (p : Four N) (ha : Alt p) :
    unpack C (measure C hc p)=p ∧
    (measure C hc p∈free C hc H ↔ p∈products C hc H) ∧
    (∀ M∈free C hc H, unpack C M∈products C hc H) :=
  ⟨retraction C hc ha,⟨free_implies_product C hc H hρ ha,product_free C hc H⟩,
    fun _ h => image_free C hc H hρ h⟩

end Criterion
end
end KSFinal
