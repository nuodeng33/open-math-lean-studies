import OrbitUpperCount
import OrbitHigh

/-! A has one more relation in the 17th-degree mean. Of the four rows
16 through 13, only three are free. For S the dilation is redundant. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace Upper

private lemma noSeven {U : ℝ[X]} (h : U ∈ spaceA) : U.natDegree ≠ 7 := by
  intro d
  have e := ((memA U).mp h).2.2.2
  rw [←d,←leadingCoeff] at e
  rw [leadingCoeff_eq_zero.mp e,natDegree_zero] at d
  contradiction

lemma product_row {U W : ℝ[X]} (hu : U ∈ spaceA) (hw : W ∈ spaceA)
    (du : U.natDegree = 9) (dw : W.natDegree = 8) :
    (U*W).coeff 13 = -2*(U*W).coeff 15 := by
  obtain ⟨_,_,u5,u7⟩ := (memA U).mp hu
  obtain ⟨_,w4,w5,w7⟩ := (memA W).mp hw
  have zu (j) (hj : 9 < j) : U.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have zw (j) (hj : 8 < j) : W.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp (disch := decide) [Finset.sum_range_succ,u5,u7,w4,w5,w7,zu,zw]
  ring

theorem first_17 {M : ℝ[X]} (h : line spaceA 1 M)
    (mon : M.Monic) (deg : M.natDegree = 17) : specialMean M := by
  obtain ⟨U,W,R,hu,hw,_,_,d,hr,he⟩ := line.one_monic boundA h mon (by omega)
  have du := boundA U hu
  have dw := boundA W hw
  have dr := boundA R hr
  have e := noSeven hu
  have f := noSeven hw
  refine ⟨⟨mon,deg⟩,?_⟩
  rw [he,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt
    (show R.natDegree < 13 by omega),coeff_eq_zero_of_natDegree_lt
    (show R.natDegree < 15 by omega),add_zero,add_zero]
  by_cases h₉ : U.natDegree = 9
  · exact product_row hu hw h₉ (by omega)
  rw [mul_comm U W]
  exact product_row hw hu (by omega) (by omega)

theorem dilation_S {a : ℝ} (ha : a ≠ 0) :
    spaceS.map (linearAffine a 0) = spaceS := by
  have stays (t : ℝ) (ht : t ≠ 0) (p : ℝ[X]) (hp : p ∈ spaceS) :
      linearAffine t 0 p ∈ spaceS := by
    obtain ⟨d,h6,h9,h11⟩ := (memS p).mp hp
    apply (memS _).mpr
    refine ⟨(linearAffine_deg t 0 ht p).trans_le d,?_⟩
    change (p.comp (C t*X+C 0)).coeff 6 = 0 ∧
      (p.comp (C t*X+C 0)).coeff 9 = 0 ∧ (p.comp (C t*X+C 0)).coeff 11 = 0
    simp only [map_zero,add_zero,OrbitZero.move_scale_coeff,h6,h9,h11,mul_zero,and_self]
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact stays _ ha _ hu
  intro hp
  exact ⟨_,stays _ (inv_ne_zero ha) _ hp,by simpa using linearAffine_inverse a 0 ha p⟩

theorem reach_S {Y : ℝ[X]} (run : reach spaceS 2 Y) :
    ∃ (p : ℝ[X]) (b : ℝ), line spaceS 2 p ∧ Y = p.comp (X+C b) := by
  obtain ⟨p,⟨V,hv,hp⟩,a,b,ha,rfl⟩ := run
  have h := map_program_affine hv a 0
  rw [dilation_S ha] at h
  refine ⟨linearAffine a 0 p,b/a,⟨_,h,Submodule.mem_map.mpr ⟨p,hp,rfl⟩⟩,?_⟩
  change _ = (p.comp (C a*X+C 0)).comp _
  rw [map_zero,add_zero,comp_assoc,mul_comp,C_comp,X_comp,mul_add,←map_mul,mul_div_cancel₀ _ ha]

#print axioms product_row
#print axioms first_17
#print axioms dilation_S
#print axioms reach_S
end Upper

end
end MF25.FullOrbit
