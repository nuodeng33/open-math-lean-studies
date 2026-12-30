import KSFinalGapProjection

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

theorem preserves (M : Actual.O) (hM : M∈Signal.equivariant (system hd) 0)
    (z : QMat) (hz : (system hd).shared 0 z) : (system hd).shared 0 (M z) := by
  intro i hi k hk
  let F := system hd
  have ht := Signal.pair_conjugation F 0 hM i hi k hk z
  rw [← hz i hi k hk,F.τ_involution] at ht
  exact (congrArg (F.τ i) ht).symm.trans (F.τ_involution i _)

theorem plain_free (M : Actual.O) (hM : M∈Signal.equivariant (system hd) 0) :
    M*plain hd B∈background ℝ d := by
  let F := system hd
  let A := F.zeroReads χ skew 0
  let T := (tr ℚ KSFull.C).smulRight (1 : QMat)
  have ht : T∈A :=
    Algebra.subset_adjoin (show T∈F.coefficients χ skew 0 from Or.inr (Or.inl rfl))
  have he : M*plain hd B=∑ i, LinearMap.mulLeft ℚ (M (B.b i))*T*LinearMap.mulLeft ℚ (B.w i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change M (plain hd B x)=_
    rw [plain_val,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change M (tr ℚ KSFull.C (B.w i*x) • B.b i) =
      M (B.b i)*(tr ℚ KSFull.C (B.w i*x) • (1:QMat))
    rw [map_smul,mul_smul_comm,mul_one]
  rw [he,background_eq ℝ hd]
  apply A.sum_mem
  intro i _
  exact A.mul_mem (A.mul_mem (F.left_right χ skew 0 _
    (preserves hd M hM _ (F.shared_Z 0 _ (B.hb i)))).1 ht)
    (F.left_right χ skew 0 _ (F.shared_Z 0 _ (B.hw i))).1

theorem shared_free (M : Actual.O) (hM : M∈Signal.equivariant (system hd) 0) :
    M*sharedProjection hd B∈background ℝ d := by
  let A := background ℝ d
  let F := system hd
  let V := LinearMap.mulLeft ℚ (F.E 0)
  have hv : V∈A := by
    unfold A
    rw [background_eq ℝ hd]
    exact (F.left_right χ skew 0 _ (F.shared_axis 0)).1
  have hm := (Signal.equivariant F 0).mul_mem hM (Signal.all_equivariant hd hv)
  rw [sharedProjection,mul_add,mul_smul_comm,← mul_assoc,← mul_assoc]
  exact A.add_mem (plain_free hd B M hM) (A.smul_mem (A.mul_mem (plain_free hd B _ hm) hv) _)

def removed : Actual.O := (64:ℚ) • sharedProjection hd B+(20:ℚ) • Signal.mixed d

theorem removable (M : Actual.O) (hM : M∈Signal.equivariant (system hd) 0)
    (h : Signal.mixed d*M*Signal.mixed d∈background ℝ d) :
    M*removed hd B∈background ℝ d := by
  rw [Signal.mixed_comm hd M hM,mul_assoc,Signal.mixed_id hd] at h
  rw [removed,mul_add,mul_smul_comm,mul_smul_comm]
  exact (background ℝ d).add_mem ((background ℝ d).smul_mem (shared_free hd B M hM) _)
    ((background ℝ d).smul_mem h _)

end Gap
end
end KSFinal
