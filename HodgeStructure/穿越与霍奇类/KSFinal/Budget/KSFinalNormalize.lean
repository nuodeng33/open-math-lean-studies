import KSFinalDomain

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}

variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace Readings
variable (r : Readings (Bundle K))

theorem denX_mem (d h : ℚ) (i : I) : r.denX d h i ∈ K i := by
  have hx : (h:ℝ)∈K i := (K i).algebraMap_mem h
  exact (K i).sub_mem (K i).one_mem
    ((K i).mul_mem ((K i).pow_mem hx 2) ((r.S d) i).property)

theorem denY_mem (h : ℚ) (i : I) : r.denY h i ∈ K i := by
  have hx : (h:ℝ)∈K i := (K i).algebraMap_mem h
  exact (K i).sub_mem (K i).one_mem
    ((K i).mul_mem ((K i).pow_mem hx 4) (r.T i).property)

def frames (d h : ℚ) (hg : r.good d h) : FamilyData K d where
  x i := (r.denX d h i)⁻¹ • r.rawX d h i
  y i := (r.denY h i)⁻¹ • r.rawY h i
  left i j := (K i).mul_mem ((K i).inv_mem (r.denX_mem d h i)) ((r.leftVector d h j) i).property
  right i j := (K i).mul_mem ((K i).inv_mem (r.denY_mem h i)) ((r.rightVector h j) i).property
  norm_left i := by
    rw [vDot_scaled,raw_normX,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hg i).1)]
  norm_right i := by
    rw [vDot_scaled,raw_normY,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hg i).2)]
  orthogonal i := by rw [vDot_scaled,raw_perp,mul_zero]

theorem scaled_period (x y : Fin 8 → ℝ) (a b : ℝ) :
    periodV ℝ d (a • x) (b • y) = (a*b) • periodV ℝ d x y := by
  have hv (z : Fin 8 → ℝ) (c : ℝ) :
      (fibre ℝ).vec (includeV ℝ d (c • z)) = c • (fibre ℝ).vec (includeV ℝ d z) := by
    rw [expandV,expandV,Finset.smul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,smul_smul]
  rw [periodV,periodV,KSClifford.System.rotation,KSClifford.System.rotation,
      hv,hv,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem unnormalized {n : ℕ} (h : ℚ) (hg : r.good d h) (i : I)
    (v : ArrayT ℚ n)
    (hm : action (periodV ℝ d ((r.frames d h hg).x i) ((r.frames d h hg).y i))
      (liftArray v) = 0) :
    action (periodV ℝ d (r.rawX d h i) (r.rawY h i)) (liftArray v) = 0 := by
  change linearAction (liftArray v)
    (periodV ℝ d ((r.denX d h i)⁻¹ • r.rawX d h i) ((r.denY h i)⁻¹ • r.rawY h i))=0 at hm
  rw [scaled_period,map_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_left
    (mul_ne_zero (inv_ne_zero (hg i).1) (inv_ne_zero (hg i).2))

theorem left_expansion (d h : ℚ) (i : I) :
    (fibre ℝ).vec (includeV ℝ d (r.rawX d h i)) =
    ∑ k, eval₀ K i (r.xcoef d h k) • base ℝ (eV d (ia k)) := by
  rw [expandV]
  simp [Fin.sum_univ_succ,rawX,leftVector,xcoef,ia,negFirst]
  abel

theorem right_expansion (d h : ℚ) (i : I) :
    (fibre ℝ).vec (includeV ℝ d (r.rawY h i)) =
    ∑ k, eval₀ K i (r.ycoef h k) • base ℝ (eV d (ib k)) := by
  rw [expandV]
  simp [Fin.sum_univ_succ,rawY,rightVector,ycoef,ib,negLast]

theorem bilinear (d h : ℚ) (i : I) :
    periodV ℝ d (r.rawX d h i) (r.rawY h i) =
    ∑ u, ∑ v, eval₀ K i (r.xcoef d h u * r.ycoef h v) • base ℝ (col d u v) := by
  rw [periodV,KSClifford.System.rotation,left_expansion,right_expansion,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_smul_comm,smul_mul_assoc,map_mul,smul_smul,col]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]

end Readings

end Budget
end
end KSFinal
