import ThinChargeNormalize

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem orthogonal_sum {a b : Matrix X X ℂ}
    (aa : a * a = a) (ba : b * a = 0) (ab : a * b = 0) (bb : b * b = b) :
    (a + b).rank = a.rank + b.rank := by
  let U := a.mulVecLin.range
  let W := b.mulVecLin.range
  have aU : ∀ x ∈ U, a.mulVecLin x = x := by
    rintro _ ⟨v,rfl⟩
    rw [← LinearMap.comp_apply, ← mulVecLin_mul, aa]
  have aW : ∀ x ∈ W, a.mulVecLin x = 0 := by
    rintro _ ⟨v,rfl⟩
    rw [← LinearMap.comp_apply, ← mulVecLin_mul, ab, mulVecLin_zero]
    rfl
  have hz : U ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (aU x hx.1).symm.trans (aW x hx.2)
  have hs : (a+b).mulVecLin.range = U ⊔ W := by
    apply le_antisymm
    · rw [mulVecLin_add]
      exact LinearMap.range_add_le _ _
    · apply sup_le
      · rintro _ ⟨v,rfl⟩
        exact ⟨a.mulVecLin v, by
          rw [← LinearMap.comp_apply, ← mulVecLin_mul, Matrix.add_mul, aa, ba, add_zero]⟩
      · rintro _ ⟨v,rfl⟩
        exact ⟨b.mulVecLin v, by
          rw [← LinearMap.comp_apply, ← mulVecLin_mul, Matrix.add_mul, ab, bb, zero_add]⟩
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hs]
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rwa [hz, finrank_bot, add_zero] at e

theorem complement_rank {a : Matrix X X ℂ} (aa : a * a = a) :
    (1 - a).rank + a.rank = Fintype.card X := by
  have c : (1 - a) * a = 0 := by rw [sub_mul, one_mul, aa, sub_self]
  have d : a * (1 - a) = 0 := by rw [mul_sub, mul_one, aa, sub_self]
  have e : (1 - a) * (1 - a) = 1 - a := by rw [mul_sub, c, sub_zero, mul_one]
  rw [← orthogonal_sum e d c aa, sub_add_cancel, Matrix.rank_one]

theorem local_size {D h : Matrix X X ℂ}
    (dd : D * D = 0) (dhd : D * h * D = D) (dhh : D * h * h = 0) :
    (1 - (D*h + h*D)).rank + 2 * D.rank = Fintype.card X := by
  have aa : D*h*(D*h) = D*h := by rw [← Matrix.mul_assoc, dhd]
  have ab : D*h*(h*D) = 0 := by rw [← Matrix.mul_assoc, dhh, Matrix.zero_mul]
  have ba : h*D*(D*h) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D D, dd, Matrix.zero_mul, Matrix.mul_zero]
  have bb : h*D*(h*D) = h*D := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc h D h, Matrix.mul_assoc, dhd]

  have ar : (D*h).rank = D.rank :=
    le_antisymm (rank_mul_le_left _ _) ((congrArg Matrix.rank dhd.symm).trans_le
      (rank_mul_le_left _ _))
  have br : (h*D).rank = D.rank := by
    rw [Matrix.mul_assoc] at dhd
    exact le_antisymm (rank_mul_le_right _ _) ((congrArg Matrix.rank dhd.symm).trans_le
      (rank_mul_le_right _ _))
  have add : (D*h + h*D) * (D*h + h*D) = D*h + h*D := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, aa, ab, ba, bb, add_zero, zero_add]
  have e := complement_rank add
  rwa [orthogonal_sum aa ba ab bb, ar, br, ← two_mul] at e

end ThinCharge.Packet
