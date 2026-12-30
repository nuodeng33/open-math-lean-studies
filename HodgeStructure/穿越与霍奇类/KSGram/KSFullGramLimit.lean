import KSFullGramSees

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

structure Triple (u v w : V6) : Prop extends Ortho u v where
  three : vdot w w = 1
  uw : vdot u w = 0
  vw : vdot v w = 0

def common3 (u v w : V6) (X : M ℝ) :=
  shared A B (negVec u) (negVec v) X ∧ negVec w*X=-(X*negVec w)

theorem Ortho.gapExact {u v : V6} (o : Ortho u v) :
    gap (mixed u v) A (zL ℝ) = 8650752 := by
  have t (i : Positions) :
      gap (mixed u v) A (sq4 (pieces u v i)) = inner (mixed u v) (pieces u v i) ^ 2 :=
    o.window.onCommon (o.commonPieces i)
  rw [←o.decomposition,map_sum]
  simp only [map_smul,smul_eq_mul,t]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,pieces,weights,
    mixedD,mixedResidual,o.mixNorm,←mul_sum,o.seeAll]
  norm_num

theorem Triple.noSquare {u v w : V6} (t : Triple u v w) {X : M ℝ} (h : common3 u v w X) :
    gap (mixed u v) A (sq4 X) = 0 :=
  t.toOrtho.window.thirdZero h.1 (vecNegative t.three).skew (vecAnti t.uw)
    (vecAnti t.vw) h.2

theorem Triple.exclusion {u v w : V6} (t : Triple u v w) :
    zL ℝ ∉ Submodule.span ℝ {T | ∃ X, common3 u v w X ∧ T = sq4 X} := by
  have a : Submodule.span ℝ {T | ∃ X, common3 u v w X ∧ T = sq4 X} ≤
      LinearMap.ker (gap (mixed u v) A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,h,rfl⟩
    exact t.noSquare h
  intro e
  have h := LinearMap.mem_ker.mp (a e)
  rw [t.toOrtho.gapExact] at h
  norm_num at h

end
end KSGram
