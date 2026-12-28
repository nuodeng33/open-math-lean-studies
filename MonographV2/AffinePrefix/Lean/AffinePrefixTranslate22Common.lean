import AffinePrefixTranslate22Endpoints
import AffinePrefixCommonRoot
import AffinePrefixCubicRoot
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
theorem continuous_transH_row (Y W : ℝ[X]) (i : ℕ) (hi : 0 < i) :
    Continuous (fun z=>(transH Y W z).coeff i) := by
  simp_rw [transH_coeff Y W _ i hi]
  fun_prop
theorem trans_arm_cont (Y W : ℝ[X]) :
    Continuous (fun z=>armZ (transH Y W z)) ∧
    Continuous (fun z=>armY (transH Y W z)) ∧
    Continuous (fun z=>armL (transH Y W z)) ∧
    Continuous (fun z=>armB (transH Y W z)) ∧
    Continuous (fun z=>armC (transH Y W z)) := by
  have c11 := continuous_transH_row Y W 11 (by decide)
  have c10 := continuous_transH_row Y W 10 (by decide)
  have c9 := continuous_transH_row Y W 9 (by decide)
  have c8 := continuous_transH_row Y W 8 (by decide)
  have c7 := continuous_transH_row Y W 7 (by decide)
  have hz : Continuous (fun z=>armZ (transH Y W z)) := by unfold armZ;fun_prop
  have hy : Continuous (fun z=>armY (transH Y W z)) := by unfold armY;fun_prop
  have hl : Continuous (fun z=>armL (transH Y W z)) := by unfold armL;fun_prop
  have hb : Continuous (fun z=>armB (transH Y W z)) := by unfold armB;fun_prop
  have hc : Continuous (fun z=>armC (transH Y W z)) := by unfold armC;fun_prop
  exact ⟨hz,hy,hl,hb,hc⟩
theorem trans_lower_cont (Y W : ℝ[X]) :
    Continuous (fun z=>(lowerRemainder (transH Y W z)).coeff 5) ∧
    Continuous (fun z=>(lowerRemainder (transH Y W z)).coeff 4) ∧
    Continuous (fun z=>(lowerRemainder (transH Y W z)).coeff 3) := by
  obtain ⟨hz,hy,hl,hb,hc⟩ := trans_arm_cont Y W
  have c6 := continuous_transH_row Y W 6 (by decide)
  have c5 := continuous_transH_row Y W 5 (by decide)
  have c4 := continuous_transH_row Y W 4 (by decide)
  have c3 := continuous_transH_row Y W 3 (by decide)
  have n5 : ∀ H:ℝ[X],(upperArm H).coeff 5=armZ H := by intro H;simp [upperArm,arm,coeff_X_pow]
  have n4 : ∀ H:ℝ[X],(upperArm H).coeff 4=armY H := by intro H;simp [upperArm,arm,coeff_X_pow]
  have n3 : ∀ H:ℝ[X],(upperArm H).coeff 3=armL H := by intro H;simp [upperArm,arm,coeff_X_pow]
  have j6 : Continuous (fun z=>(upperRemainder (transH Y W z)).coeff 6) := by
    simp_rw [upperRemainder,coeff_sub,upperArm,sq6]
    fun_prop
  have j5 : Continuous (fun z=>(upperRemainder (transH Y W z)).coeff 5) := by
    simp_rw [upperRemainder,coeff_sub,upperArm,sq5]
    fun_prop
  have j4 : Continuous (fun z=>(upperRemainder (transH Y W z)).coeff 4) := by
    simp_rw [upperRemainder,coeff_sub,upperArm,sq4]
    fun_prop
  have j3 : Continuous (fun z=>(upperRemainder (transH Y W z)).coeff 3) := by
    simp_rw [upperRemainder,coeff_sub,upperArm,sq3]
    fun_prop
  constructor
  · simp_rw [lowerRemainder,coeff_sub,coeff_C_mul,n5];fun_prop
  constructor
  · simp_rw [lowerRemainder,coeff_sub,coeff_C_mul,n4];fun_prop
  · simp_rw [lowerRemainder,coeff_sub,coeff_C_mul,n3];fun_prop
theorem affine_F (θ : Parameters) (H : ℝ[X]) (q : ℝ) :
    missing (transformed θ 1 q) (upperArm H) =
      cub 20 (10*armZ H) (4*armY H-6*depressedA θ)
      (armL H-depressedA θ*armZ H-depressedB θ) q := by
  unfold missing transformed upperArm cub
  simp [arm,coeff_X_pow]
  ring
theorem affine_G (θ : Parameters) (H : ℝ[X]) (hd : H.natDegree=12) (hm : H.Monic) (q : ℝ) :
    missing (transformed θ 1 q) (lowerRemainder H) =
      qua (10*(lowerRemainder H).coeff 5) (4*(lowerRemainder H).coeff 4)
      ((lowerRemainder H).coeff 3-depressedA θ*(lowerRemainder H).coeff 5) q := by
  have zero := coeff_eq_zero_of_natDegree_lt ((lowerRemainder_cap H hd hm).trans_lt (by decide : 5<6))
  unfold missing transformed qua
  simp [zero]
  ring
theorem translate22_monic_all (θ : Parameters) (Y : ℝ[X])
    (dim : Y.natDegree=22) (mon : Y.Monic) :
    ∃ q,runs θ 2 (taylor q Y) := by
  obtain ⟨W,root⟩ := root_exists (s:=11) (by decide) mon (by simpa using dim)
  let H := transH Y W
  let B := fun z=>10*armZ (H z)
  let Cc := fun z=>4*armY (H z)-6*depressedA θ
  let D := fun z=>armL (H z)-depressedA θ*armZ (H z)-depressedB θ
  let E := fun z=>lowerRemainder (H z)
  let a := fun z=>10*(E z).coeff 5
  let b := fun z=>4*(E z).coeff 4
  let c := fun z=>(E z).coeff 3-depressedA θ*(E z).coeff 5
  obtain ⟨cz,cy,cl,_,_⟩ := trans_arm_cont Y W
  obtain ⟨ce5,ce4,ce3⟩ := trans_lower_cont Y W
  have cB : Continuous B := by unfold B H;fun_prop
  have cC : Continuous Cc := by unfold Cc H;fun_prop
  have cD : Continuous D := by unfold D H;fun_prop
  have ca : Continuous a := by unfold a E H;fun_prop
  have cb : Continuous b := by unfold b E H;fun_prop
  have cc : Continuous c := by unfold c E H;fun_prop
  have cr : Continuous (fun z=>res3x2 20 (B z) (Cc z) (D z) (a z) (b z) (c z)) := by
    unfold res3x2;fun_prop
  obtain ⟨hp,hn⟩ := trans_two_signs root (depressedA θ)
  obtain ⟨z,q,hF,hG⟩ := common_root_family (fun _=>20) B Cc D a b c
    (fun _=>by norm_num) (fun z=>real_cubic20 (B z) (Cc z) (D z)) ca cb cc cr hp hn
  obtain ⟨hm,hd⟩ := transH_monic root z
  refine ⟨q+θ.u/4,translate22_realize root dim mon θ z q ?_ ?_⟩
  · rw [affine_F];exact hF
  · rw [affine_G _ _ hd hm];exact hG
#print axioms translate22_monic_all
theorem translate22_all (θ : Parameters) (Y : ℝ[X]) (dim : Y.natDegree=22) :
    ∃ q,runs θ 2 (taylor q Y) := by
  let Y0 := monicAt 22 Y
  obtain ⟨mon,hd⟩ := monicAt_row dim (by decide : 0<22)
  obtain ⟨q,V,hp,hm⟩ := translate22_monic_all θ Y0 hd mon
  have hnz : Y≠0 := by intro h; simp [h] at dim
  have hc : Y.coeff 22≠0 := by rw [←dim,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hnz
  have recover : C (Y.coeff 22)*taylor q Y0=taylor q Y := by
    unfold Y0 monicAt
    rw [taylor_mul,taylor_C,←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have h := mul_C_mem (Y.coeff 22) hm
  rw [recover] at h
  exact ⟨q,V,hp,h⟩
#print axioms translate22_all

end
end StructureCompetition.PrefixFamilies
