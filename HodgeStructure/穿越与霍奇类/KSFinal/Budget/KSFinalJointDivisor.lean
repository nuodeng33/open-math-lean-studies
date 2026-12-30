import KSFinalShortBlind

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


open KSFinal.Forms KSClifford KSClifford.System
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace FamilyData
variable (F : FamilyData K d)

theorem square_in [Nonempty I] {D : QMat} (h : ∀ i, typeTwo d (F.x i) (F.y i) D) :
    read (halfWedge D) ∈ F.maps := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨E,_,hh,hD⟩ := split_two (F.orthogonal i₀) D (h i₀)
  have hE : ∀ i, intertwines ℝ d (F.x i) (F.y i) E.transpose := by
    intro i
    obtain ⟨E',hE',_,h'⟩ := split_two (F.orthogonal i) D (h i)
    have he : E=E' := Actual.χ.isUnit.mul_left_cancel (hD.symm.trans h')
    rw [he]
    exact hE'
  let A := F.maps
  let S := (tr ℚ KSFull.C).smulRight (1 : QMat)
  let L := LinearMap.mulLeft ℚ E
  let R := LinearMap.mulRight ℚ E
  let J := adjoint Actual.χ Actual.skew
  have hs : S∈A := Algebra.subset_adjoin
    (show S∈F.letters from Or.inr (Or.inl rfl))
  have hl : L∈A := Algebra.subset_adjoin
    (show L∈F.letters from Or.inr (Or.inr ⟨E,hE,Or.inl rfl⟩))
  have hr : R∈A := Algebra.subset_adjoin
    (show R∈F.letters from Or.inr (Or.inr ⟨E,hE,Or.inr rfl⟩))
  have hj : J.ρ∈A := Algebra.subset_adjoin (show J.ρ∈F.letters from Or.inl rfl)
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


theorem shared_read [Nonempty I] {ω : Packet} (h : ω∈F.products) : read ω∈F.maps := by
  have hm : F.products ≤ F.maps.toSubmodule.comap readMap := by
    rw [products,Submodule.span_le]
    rintro _ ⟨A,B,hA,hB,rfl⟩
    change readMap (product A B) ∈ F.maps
    rw [product,map_sub,map_sub]
    exact F.maps.sub_mem (F.maps.sub_mem (F.square_in (fun i => two_add _ _ (hA i) (hB i)))
      (F.square_in hA)) (F.square_in hB)
  exact hm h

theorem one_use (hd : d≠0) :
    ∃ U ∈ F.maps, ∃ V ∈ F.maps, wanted d = U * (read observedQ + V) := by
  obtain ⟨U,hU,V,hV,he⟩ := (exact_original ℝ hd).2
  exact ⟨U,F.basic_le hU,V,F.basic_le hV,he⟩

theorem free_of_divisors [Nonempty I] (hd : d≠0) (h : observedQ∈F.products) :
    wanted d∈F.maps := by
  obtain ⟨U,hU,V,hV,he⟩ := F.one_use hd
  rw [he]
  exact F.maps.mul_mem hU (F.maps.add_mem (F.shared_read h) hV)

end FamilyData

end Budget
end
end KSFinal
