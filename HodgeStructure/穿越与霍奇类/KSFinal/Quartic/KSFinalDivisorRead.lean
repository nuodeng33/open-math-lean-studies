import KSFinalDivisors

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


abbrev Packet := Fourth ℚ KSFull.C
abbrev read (ω : Packet) : O := measure Actual.χ Actual.skew ω

theorem read_linear (ω η : Packet) (a : ℚ) : read (ω+a • η) = read ω + a • read η := by
  apply LinearMap.ext
  intro X
  exact measure_linear Actual.χ Actual.skew X ω η a

def readMap : Packet →ₗ[ℚ] O where
  toFun := read
  map_add' ω η := by simpa using read_linear ω η 1
  map_smul' a ω := by
    have h0 : read 0 = 0 := LinearMap.ext (Forms.measure_zero Actual.χ Actual.skew)
    simpa only [h0,zero_add,RingHom.id_apply] using read_linear 0 ω a

theorem read_divisor {D : QMat} (he : vDot ℝ d x y = 0) (h : typeTwo d x y D) :
    read (halfWedge D) ∈ periodMaps d x y := by
  obtain ⟨E,hE,hh,hD⟩ := split_two he D h
  let A := periodMaps d x y
  let S := (tr ℚ KSFull.C).smulRight (1 : QMat)
  let L := LinearMap.mulLeft ℚ E
  let R := LinearMap.mulRight ℚ E
  let J := adjoint Actual.χ Actual.skew
  have hs : S∈A := Algebra.subset_adjoin
    (show S∈periodLetters d x y from Or.inr (Or.inl rfl))
  have hl : L∈A := Algebra.subset_adjoin
    (show L∈periodLetters d x y from Or.inr (Or.inr ⟨E,hE,Or.inl rfl⟩))
  have hr : R∈A := Algebra.subset_adjoin
    (show R∈periodLetters d x y from Or.inr (Or.inr ⟨E,hE,Or.inr rfl⟩))
  have hj : J.ρ∈A := Algebra.subset_adjoin (show J.ρ∈periodLetters d x y from Or.inl rfl)
  have hm : J.mask∈A := A.smul_mem (A.add_mem A.one_mem hj) _
  have hv : read (halfWedge D) = (L*S*L-(2:ℚ) • (R*L))*J.mask := by
    apply LinearMap.ext
    intro u
    change measure Actual.χ Actual.skew (halfWedge D) u = _
    rw [measure_val,hD,mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply]
    have hu := Forms.contracted_axis Actual.χ Actual.skew E (J.mask u)
      ((adjoint_fixed Actual.χ Actual.skew _).mpr hh) (J.mask_image u)
    change -((Actual.χ⁻¹).val * contraction (halfWedge (Actual.χ.val*E))
         (J.mask u*(Actual.χ⁻¹).val)) =
      E*(tr ℚ KSFull.C (E*J.mask u) • (1:QMat)) - (2:ℚ) • (E*J.mask u*E)
    rw [mul_smul_comm,mul_one]
    exact hu
  rw [hv]
  exact A.mul_mem (A.sub_mem (A.mul_mem (A.mul_mem hl hs) hl)
    (A.smul_mem (A.mul_mem hr hl) _)) hm

theorem read_products (he : vDot ℝ d x y = 0) {ω : Packet}
    (h : ω ∈ generatedByTwo d x y) : read ω ∈ periodMaps d x y := by
  have hm : squares d x y ≤ (periodMaps d x y).toSubmodule.comap readMap := by
    rw [squares,Submodule.span_le]
    rintro _ ⟨A,ha,rfl⟩
    exact read_divisor he ha
  rw [products_eq] at h
  exact hm h

end Quartic
end
end KSFinal
