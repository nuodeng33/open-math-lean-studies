module

public import LogRank.SwapDualExact

/-! Orient the vector weights so the gain is positive semidefinite with no greater test cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapSignal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm BlockMoment SwapBasis SwapDual
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}
variable {w : X → I → ℝ}

omit [Fintype X] in
theorem positive (M : Matrix I J ℝ) :
    ∃ U : Matrix I J ℝ, PolarTest U ∧ (M*Uᵀ).PosSemidef ∧ (M*Uᵀ).trace = nuclear M := by
  classical
  have hx : (M*Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose M
  let P := Classical.choose (root_exists hx)
  obtain ⟨hp,he⟩ : P.PosSemidef ∧ P*P = M*Mᵀ := Classical.choose_spec (root_exists hx)
  obtain ⟨L,hl,hk,hcomm⟩ := inverse_range hp
  let U := L*M
  have hu : U*Uᵀ = L*P := by
    unfold U
    rw [transpose_mul,hl,← Matrix.mul_assoc,Matrix.mul_assoc L M,← he,
      ← Matrix.mul_assoc L,← hcomm,hk,hcomm]
  have hv : M*Uᵀ = P := by
    unfold U
    rw [transpose_mul,hl,← Matrix.mul_assoc,← he,Matrix.mul_assoc,hcomm,← Matrix.mul_assoc,hk]
  refine ⟨U,PolarTest.of_projection ?_,by rw [hv]; exact hp,by rw [hv]; rfl⟩
  rw [hu,Matrix.mul_assoc L,← Matrix.mul_assoc P,hk]


omit [Fintype J] in
theorem rotated (U : Matrix I I ℝ) (w : X → I → ℝ) :
    gain a x (fun i => U *ᵥ w i) = gain a x w * Uᵀ := by
  rw [gain,gain,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  ext l p
  simp only [Matrix.mul_apply,vecMulVec_apply,transpose_apply,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
theorem trace_gain (w : X → I → ℝ) :
    (gain a x w).trace = response a x w := by
  change (∑ i, vecMulVec (a i-a x) (w i)).trace = ∑ i, w i ⬝ᵥ (a i-a x)
  rw [Matrix.trace_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm]
  rfl

theorem orient (hs : 0 ≤ s)
    (hw : s * nuclear (SwapDual.test a g x w) < response a x w) :
    ∃ v : X → I → ℝ, (gain a x v).PosSemidef ∧
      s * nuclear (SwapDual.test a g x v) < (gain a x v).trace := by
  obtain ⟨U,hu,hp,ht⟩ := positive (gain a x w)
  refine ⟨fun i => U *ᵥ w i,by rw [rotated]; exact hp,?_⟩
  rw [rotated,ht,pay_rotate]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (nuc_mul (polar_repeat (J := J) (flip hu)) _) hs)
  exact hw.trans_le ((trace_gain w).symm.trans_le (nuclear_trace _))

end LogRank.SwapSignal
