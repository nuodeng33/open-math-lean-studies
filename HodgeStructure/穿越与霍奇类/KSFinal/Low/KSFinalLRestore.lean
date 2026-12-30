import KSFinalLSeparate

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



variable {p : Packet} {L : QMat} {δ : ℚ}

def alternated : Packet →ₗ[ℚ] Packet where
  toFun q i j k l := q i j k l - q i k j l + q i l j k
  map_add' u v := by
    funext i j k l
    simp only [Pi.add_apply]
    abel
  map_smul' t u := by
    funext i j k l
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,mul_sub]

theorem alt_val (p : Packet) (i j k l : Ix) :
    alternated p i j k l = p i j k l - p i k j l + p i l j k := rfl

theorem alt_omega (ha : alternating p) (i j k l : Ix) :
    alternated p i j k l = 3 * p i j k l := by
  rw [alt_val,(ha i j k l).2.1,(ha i j k l).2.2]
  ring

theorem fixed_coord (hs : symmetric p) (hl : fixed L p) (ha : alternating p)
    (i j k l : Ix) :
    (∑ v, L j v * p i v k l) - (∑ v, L k v * p i v j l) + (∑ v, L l v * p i v j k) =
      -(L*slab k l p) i j := by
  have hh := congrArg (fun f : Packet => f i j k l) hl
  change row L p k l i j = -row L p i j k l at hh
  have h₁ (v) : p v l i j = -p i v j l :=
    (congrArg (fun f : Packet => f i j v l) hs).trans (ha i v j l).2.1
  have h₂ (v) : p k v i j = p i v j k :=
    (congrArg (fun f : Packet => f i j k v) hs).trans (ha i j k v).2.2.symm
  rw [row_val,row_val] at hh
  simp only [h₁,h₂,mul_neg,Finset.sum_neg_distrib] at hh
  rw [Matrix.mul_apply]
  simp only [slab_val]
  linear_combination hh

theorem double_val (hL : L*L=δ • (1:QMat)) (i j k l : Ix) :
    double L p i j k l = 2 * (δ * p i j k l +
      ∑ u, L i u * (∑ v, L j v * p u v k l)) := by
  have h := square_pair hL (slab k l p)
  rw [mul_assoc L] at h
  change D₂ L (D₂ L (slab k l p)) i j = _
  rw [h,Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,slab_val,Matrix.mul_apply,Matrix.transpose_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]

theorem restore (hs : symmetric p) (hl : fixed L p) (ha : alternating p)
    (hL : L*L=δ • (1:QMat)) :
    alternated (double L p) = (4*δ) • p := by
  funext i j k l
  have hh : ∑ u, L i u * ((∑ v, L j v * p u v k l) -
        (∑ v, L k v * p u v j l) + (∑ v, L l v * p u v j k)) = -(δ * p i j k l) := by
    simp only [fixed_coord hs hl ha,mul_neg,Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply,← mul_assoc,hL,smul_mul_assoc,one_mul,
      Matrix.smul_apply,smul_eq_mul,slab_val]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hh
  rw [alt_val,double_val hL,double_val hL,double_val hL,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  have hv := alt_omega ha i j k l
  rw [alt_val] at hv
  linear_combination 2 * hh + 2 * δ * hv

end Low
end
end KSFinal
