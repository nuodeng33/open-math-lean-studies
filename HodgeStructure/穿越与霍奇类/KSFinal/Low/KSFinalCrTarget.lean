import KSFinalCrJoint

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


theorem axis_map {J : Type} [Fintype J] (G : Family ℚ J (Mat N)) (j : J) :
    axisLine G j = (G.ν j * tr ℚ N 1)⁻¹ • collapse (G.E j) (G.E j) := by
  apply LinearMap.ext
  intro x
  rw [axisLine_apply,LinearMap.smul_apply,collapsed,mul_smul]
  rfl

theorem project_raw {J : Type} [Fintype J] (G : Family ℚ J (Mat N)) :
    G.proj (tr ℚ N)= ∑ j, axisLine G j := by
  apply LinearMap.ext
  intro x
  rw [Family.proj_val,LinearMap.sum_apply]
  rfl

theorem raw_alt {J : Type} [Fintype J] (G : Family ℚ J (Mat N))
    (hg : ∀ i, (adjoint C hc).ρ (G.E i) = G.E i) :
    alt (kernel C (G.proj (tr ℚ N))) =
      (8*(tr ℚ N 1)⁻¹) • packet G C := by
  rw [project_raw,map_sum,map_sum,packet,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [axis_map,map_smul,map_smul,kernel_collapse,
    alt_square _ (skew_axis C hc _ (hg i)),smul_smul,smul_smul]
  congr 1
  rw [mul_inv_rev]
  ring

theorem project_unpack {J : Type} [Fintype J] (G : Family ℚ J (Mat N))
    (hg : ∀ i, (adjoint C hc).ρ (G.E i) = G.E i)
    (hn : tr ℚ N 1 = 32) : unpack C (G.proj (tr ℚ N)) = (96:ℚ)⁻¹ • packet G C := by
  rw [unpack_val,raw_alt C hc G hg,hn,smul_smul]
  norm_num

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)


theorem read_projector (hd : d ≠ 0) :
    unpack Actual.χ ((system hd).proj (tr ℚ KSFull.C)) = (96:ℚ)⁻¹ • observedQ := by
  rw [project_unpack Actual.χ Actual.skew _ (fun i =>
      (adjoint_fixed _ _ _).mpr (compatible hd i)),packet_measured hd]
  change (1:QMat).trace=32
  rw [Matrix.trace_one]
  norm_num [KSFull.C]

theorem marker_free (hd : d≠0) :
    axisLine (system hd) 0∈F.maps := by
  apply F.basic_le
  rw [background_eq ℝ hd]
  exact (system hd).line_background Actual.χ Actual.skew 0

theorem omega_from_target [Nonempty I] (hd : d ≠ 0) (h : wanted d∈F.maps) :
    observedQ ∈ F.products := by
  have hm : (system hd).proj (tr ℚ KSFull.C)∈F.maps := by
    rw [← line_restore _ 0,target hd]
    exact F.maps.add_mem h (marker_free F hd)
  have ht := image_free _ _ _ (joint_invariant F) hm
  rw [products_eq F,read_projector hd] at ht
  have he := F.products.smul_mem (96:ℚ) ht
  rwa [smul_inv_smul₀ (by norm_num : (96:ℚ)≠0)] at he

theorem observed_alt : Alt observedQ := by
  rw [actualOmega]
  have hx (i) := actual.compat i
  have hs (i) (k l) : actual.P i l k = - actual.P i k l :=
    congrArg (fun z : QMat => z k l) (hx i)
  have h (i) : Alt (halfWedge (actual.P i)) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro a b c e
    · simp only [halfWedge]
      rw [hs i a b];ring
    · simp only [halfWedge]
      rw [hs i c e];ring
    · simp only [halfWedge]
      rw [hs i a c,hs i b e,hs i b c,hs i a e];ring
    · simp only [halfWedge]
      rw [hs i b c];ring
  have he : actual.omega = ∑ i, (actual.ν i)⁻¹ • halfWedge (actual.P i) := by
    funext a b c e
    simp only [Finset.sum_apply]
    rfl
  rw [he]
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c e <;>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_neg_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _
  · rw [(h i).first a b c e,mul_neg]
  · rw [(h i).last a b c e,mul_neg]
  · rw [(h i).flip a b c e]
  · rw [(h i).middle a b c e,mul_neg]

/-- No condition on the special endomorphisms of the period family. -/
theorem every_family [Nonempty I] (hd : d ≠ 0) :
    (wanted d ∈ F.maps ↔ observedQ∈F.products) ∧
    (read observedQ ∈ F.maps ↔ observedQ∈F.products) :=
  ⟨⟨omega_from_target F hd,F.free_of_divisors hd⟩,arbitrary F observed_alt⟩

end Criterion
end
end KSFinal
