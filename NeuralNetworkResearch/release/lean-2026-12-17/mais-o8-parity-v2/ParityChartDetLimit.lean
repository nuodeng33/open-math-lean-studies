import ParityChartFrozenDet
/-! # Determinant and relative effective Jacobian on the actual convex tube. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def standard4 : OrthonormalBasis (Fin 4) ℝ (Flat 1) :=
  (EuclideanSpace.basisFun (Fin 1 × Fin 4) ℝ).reindex idx4.symm

theorem standard4_eq (i : Fin 4) : standard4 i = coords 1 (unit4 i) := by
  rw [standard4,OrthonormalBasis.reindex_apply,Equiv.symm_symm,EuclideanSpace.basisFun_apply,unit4,
    ContinuousLinearEquiv.apply_symm_apply]

theorem frozen4_det_at_endpoint {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    (fderiv ℝ (frozen4 η M) (coords 1 S)).det =
      -(limitQ η (u S)-1) - ∑ j, upper4 η M S j ^ 2 := by
  let A := fderiv ℝ (frozen4 η M) (coords 1 S)
  have he : LinearMap.toMatrix standard4.toBasis standard4.toBasis A.toLinearMap = entry4 η M S := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis,OrthonormalBasis.repr_apply_apply,standard4_eq,standard4_eq]
    change ⟪coords 1 (unit4 i),A (coords 1 (unit4 j))⟫ = _
    have hA : A (coords 1 (unit4 j)) = coords 1 (Frozen.D η M S (unit4 j)) := by
      dsimp only [A]
      rw [frozen4_deriv]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hA,entry4,real_inner_comm]
  change LinearMap.det A.toLinearMap = _
  rw [←LinearMap.det_toMatrix standard4.toBasis,he]
  exact entry4_det ha hmask

theorem frozen4_det_lower {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2)
    (hq : 0 ≤ limitQ η (u S)-1) :
    limitQ η (u S)-1 ≤ |(fderiv ℝ (frozen4 η M) (coords 1 S)).det| := by
  have hs : 0 ≤ ∑ j : Fin 3, upper4 η M S j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [frozen4_det_at_endpoint ha hmask,abs_of_nonpos (by linarith only [hs,hq])]
  linarith only [hs]

#print axioms frozen4_det_at_endpoint
#print axioms frozen4_det_lower

theorem frozen9_relative {η : ℝ} {M : Finset Site} {U : Set (Flat 1)}
    (hU : Convex ℝ U) (hk : IsCompact U) {qlo d : ℝ} (hlo : 0 < qlo) (hlo' : qlo ≤ 1)
    (hd : 0 < d)
    (hterm : ∀ y ∈ U, let S := (coords 1).symm y
      a S = 0 ∧ qlo ≤ limitQ η (u S)-1 ∧
        ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    ∃ δ > 0, Set.InjOn (frozen4 η M) (Metric.thickening δ U) ∧
      ∀ y ∈ U, ∀ x, dist x y < δ →
        (1-d)*(limitQ η (u ((coords 1).symm y))-1) ≤ |(fderiv ℝ (frozen4 η M) x).det| := by
  let f (z : Flat 1) := |(fderiv ℝ (frozen4 η M) z).det|
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp
    ((frozen4_contDiff η M).continuous_fderiv (by simp))).abs
  have hc : UniformContinuousOn f (Metric.cthickening 1 U) :=
    hk.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp hc (d*qlo) (mul_pos hd hlo)
  obtain ⟨R,hR,hR'⟩ := frozen_physical_tube hU hk hlo hlo' hterm
  let δ := min 1 (min r R)
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hr hR)
  have hδ1 : δ ≤ 1 := min_le_left ..
  have hδr : δ ≤ r := (min_le_right ..).trans (min_le_left ..)
  have hδR : δ ≤ R := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ,hR'.mono (Metric.thickening_mono hδR U),?_⟩
  intro y hy x hxy
  let S := (coords 1).symm y
  have hS : coords 1 S = y := ContinuousLinearEquiv.apply_symm_apply _ _
  obtain ⟨hy₀,hy₁,hy₂⟩ := hterm y hy
  have hyq : limitQ η (u S)-1 ≤ f y := by
    rw [←hS]
    exact frozen4_det_lower hy₀ hy₂ (hlo.le.trans hy₁)
  have hxU : x ∈ Metric.cthickening 1 U := by
    exact Metric.mem_cthickening_of_dist_le x y 1 U hy (hxy.le.trans hδ1)
  have hyU : y ∈ Metric.cthickening 1 U := Metric.self_subset_cthickening _ hy
  have hb := hr' x hxU y hyU (hxy.trans_le hδr)
  rw [Real.dist_eq] at hb
  have hf' := (abs_lt.mp hb).1
  change (1-d)*(limitQ η (u S)-1) ≤ f x
  nlinarith only [hyq,hf',mul_le_mul_of_nonneg_left hy₁ hd.le]

#print axioms frozen9_relative

end MAIS.CoinLine.ParityChart
