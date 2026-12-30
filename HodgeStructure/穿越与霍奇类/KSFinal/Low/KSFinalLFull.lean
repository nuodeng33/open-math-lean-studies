import KSFinalLVolume

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


namespace Adapted
variable {F : FamilyData K d} (Q : Adapted F)


def pX (i : I) (j : V4) :=
  vDot ℝ d (F.x i) (cast8 (Q.moving.x j)) / (Q.moving.w j:ℝ)

def pY (i : I) (j : V4) :=
  vDot ℝ d (F.y i) (cast8 (Q.moving.x j)) / (Q.moving.w j:ℝ)

theorem spin_sum (a : V4 → ℝ) :
    (fibre ℝ).vec (includeV ℝ d (∑ j, a j • cast8 (Q.moving.x j))) =
      ∑ j, a j • base ℝ (Q.moving.letter j) := by
  simp only [Block.letter,← real_vector,expandV,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

theorem real_period (i : I) :
    periodV ℝ d (F.x i) (F.y i) =
    ∑ j, ∑ k, (Q.pX i j * Q.pY i k) • base ℝ (Q.moving.g j k) := by
  have hx : ∑ j, Q.pX i j • cast8 (Q.moving.x j) = F.x i := Q.actual_X i
  have hy : ∑ j, Q.pY i j • cast8 (Q.moving.x j) = F.y i := Q.actual_Y i
  rw [periodV,KSClifford.System.rotation,← hx,← hy,Q.spin_sum,Q.spin_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,Block.g,map_mul,
    show ∀ j k, Q.pY i j * Q.pX i k = Q.pX i k * Q.pY i j from fun j k => mul_comm _ _]

theorem commuting (Z : QMat) (hZ : ∀ i j, Q.moving.g i j *Z = Z* Q.moving.g i j)
    (i : I) : intertwines ℝ d (F.x i) (F.y i) Z := by
  rw [intertwines,Q.real_period i]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,← map_mul,hZ]

theorem common_of_spin (D : QMat) (hs : D.transpose= -D)
    (hc : ∀ i j, i≠j → D₂ (Q.moving.g i j) D=0) (i : I) :
    typeTwo d (F.x i) (F.y i) D := by
  let Z := D * actual.dual
  have he : Z*actual.χ = D := by unfold Z; rw [mul_assoc,actual.inverse',mul_one]
  have hz (j k) : Q.moving.g j k * Z = Z * Q.moving.g j k := by
    by_cases h : j=k
    · subst k
      rw [Block.g,Q.moving.square,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
    have ht := hc j k h
    rw [← he,actual.dPlane (Q.moving.g_chi _ _ h)] at ht
    have hu := congrArg (· * actual.dual) ht
    rw [mul_assoc,actual.inverse,mul_one,zero_mul] at hu
    exact sub_eq_zero.mp hu
  refine ⟨hs,?_⟩
  rw [← he]
  exact (tensor_two_iff _ _).mp ((pair_intertwines (F.orthogonal i) Z).mpr (Q.commuting Z hz i))

theorem moving_mem : Q.moving.pack ∈ F.products := by
  apply double_recovery F Q.moving.vol_sq Q.moving.disc_ne Q.moving.sym_pack
    Q.moving.vol_fixed Q.moving.alt_pack
  intro k l i
  exact Q.common_of_spin _ (skew_double _ Q.moving.alt_pack k l)
    (fun j a h => Q.moving.slab_fixed j a h k l) i

theorem fixed_type (j : V4) (i : I) :
    typeTwo d (F.x i) (F.y i) (Q.fixedBlock.blade j) := by
  obtain ⟨hx,hy⟩ := ker_perp F (Q.kernel j) i
  have hu := transverse (F.x i) (F.y i) _ hx hy
  exact ⟨Q.fixedBlock.skew j, (tensor_two_iff _ _).mp
    ((pair_intertwines (F.orthogonal i) _).mpr hu)⟩

end Adapted

end Low
end
end KSFinal
