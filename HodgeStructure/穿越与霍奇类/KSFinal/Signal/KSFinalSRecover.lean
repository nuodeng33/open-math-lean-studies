import KSFinalSReduction

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (B : TraceFrame F.Z (tr ℚ N) 4)
include hf

theorem line_mask (j : I) (x : Square ℚ N) :
    lineMask (F.E j) (F.ν j) ((adjoint C hc).mask x) =
      (adjoint C hc).mask (lineMask (F.E j) (F.ν j) x) := by
  let J := adjoint C hc
  rw [J.mask_val,map_smul,map_add,J.mask_val]
  have h : lineMask (F.E j) (F.ν j) (J.ρ x) =
      J.ρ (lineMask (F.E j) (F.ν j) x) := by
    rw [F.line_conj,F.line_conj,map_smul,map_sub,F.τ_adjoint J hf]
  rw [h]

theorem self_split (j : I) (y : Square ℚ N) (hy : F.τ j y = -y) :
    y = (adjoint C hc).mask y + (F.ν j)⁻¹ • (F.E j*((adjoint C hc).mask (F.E j*y))) := by
  let J := adjoint C hc
  have he : F.E j*J.ρ y=-(J.ρ y*F.E j) := by
    rw [← F.shift,← F.τ_adjoint J hf,hy,map_neg,neg_mul]
  have hh : F.E j*J.ρ (F.E j*y) = -(F.ν j • J.ρ y) := by
    rw [J.reverse,hf,← mul_assoc,he,neg_mul,mul_assoc,F.sq,mul_smul_comm,mul_one]
  rw [J.mask_val,J.mask_val,mul_smul_comm,mul_add,← mul_assoc,F.sq,smul_mul_assoc,
    one_mul,hh,← smul_neg,← smul_add,smul_comm (F.ν j)⁻¹,
    inv_smul_smul₀ (F.nz j),← smul_add,show y+J.ρ y+(y+ -J.ρ y)=y+y by abel,
    ← two_smul ℚ,smul_smul,invOf_mul_self,one_smul]

theorem average_split (j : I) :
    B.average * lineMask (F.E j) (F.ν j) =
      reduce F C hc B j + (F.ν j)⁻¹ •
        (LinearMap.mulLeft ℚ (F.E j)*reduce F C hc B j*LinearMap.mulLeft ℚ (F.E j)) := by
  let D := lineMask (F.E j) (F.ν j)
  let J := adjoint C hc
  apply LinearMap.ext
  intro x
  have hτ : F.τ j (D x)=-(D x) := by
    unfold D
    rw [F.line_conj,map_smul,map_sub,F.τ_involution,← smul_neg,neg_sub]
  have he : D (F.E j*x)=F.E j*D x := by
    unfold D
    rw [F.line_conj,F.line_conj,F.τ_mul,(F.τ_fixed j _).mpr rfl,mul_smul_comm,mul_sub]
  change B.average (D x) = reduce F C hc B j x +
    (F.ν j)⁻¹ • (F.E j*reduce F C hc B j (F.E j*x))
  have h := congrArg B.average (self_split F C hc hf j (D x) hτ)
  rw [map_add,map_smul,B.average_left (F.E j) _ (central_letter F j)] at h
  rw [reduce_value,reduce_value,line_mask F C hc hf,line_mask F C hc hf,he]
  exact h

theorem sandwich_avg [DecidableEq I] (j : I) :
    B.average * lineMask (F.E j) (F.ν j) ∈
      sandwich (F.zeroReads C hc j) (reduce F C hc B j) := by
  let T := sandwich (F.zeroReads C hc j) (reduce F C hc B j)
  have hl := (F.left_right C hc j _ (F.shared_axis j)).1
  rw [average_split F C hc hf B j]
  exact T.add_mem (middle _ _) (T.smul_mem _ (Submodule.subset_span ⟨_,hl,_,hl,rfl⟩))

end Signal
end
end KSFinal
