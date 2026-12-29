module

public import LogRank.SwapDualLanes

/-! The same inequality controls vector weights of every finite output dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

variable [Fintype Z]

omit [Fintype J] [Fintype X] in
theorem flip {U : Matrix I Z ℝ} (hu : PolarTest U) : PolarTest Uᵀ := by
  intro V _ B
  let A := B * Uᵀ
  have he : (A * U * Bᵀ).trace = mass A := by
    unfold mass
    congr 1
    rw [Matrix.mul_assoc,show Aᵀ = U*Bᵀ by rw [show A = B * Uᵀ from rfl,transpose_mul,transpose_transpose]]
  have hd := trace_cauchy (A * U) B
  rw [he,sq] at hd
  rcases (mass_nn A).eq_or_lt with h|h
  · exact h.symm.trans_le (mass_nn B)
  exact le_of_mul_le_mul_left
    (hd.trans (mul_le_mul_of_nonneg_right (hu A) (mass_nn B))) h

def gain (a : X → I → ℝ) (x : X) (w : X → Z → ℝ) : Matrix I Z ℝ :=
  ∑ i, vecMulVec (a i - a x) (w i)

def spendOn (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (w : X → Z → ℝ) :
    Matrix I (Z × J) ℝ :=
  ∑ i, vecMulVec (a i) (tensor (w i) (g i - g x))

omit [Fintype I] in
theorem pay_rotate (U : Matrix I Z ℝ) (w : X → Z → ℝ) :
    test a g x (fun i => U *ᵥ w i) = spendOn a g x w * repeatOn J Uᵀ := by
  change (∑ i, vecMulVec (a i) (tensor (U *ᵥ w i) (g i-g x))) = _
  rw [spendOn,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  ext l p
  simp only [Matrix.mul_apply,vecMulVec_apply,tensor,Fintype.sum_prod_type,repeatOn,
    of_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,transpose_apply]
  simp only [mulVec,dotProduct,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
theorem get_rotate (U : Matrix I Z ℝ) (w : X → Z → ℝ) :
    response a x (fun i => U *ᵥ w i) = (gain a x w * Uᵀ).trace := by
  change (∑ i, (U *ᵥ w i) ⬝ᵥ (a i-a x)) = _
  rw [gain,Matrix.sum_mul,Matrix.trace_sum]
  apply sum_congr rfl
  intro i _
  rw [outer_pair,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm]

theorem Bound.amplified (hf : Bound a g x s) (hs : 0 ≤ s) (w : X → Z → ℝ) :
    nuclear (gain a x w) ≤ s * nuclear (spendOn a g x w) := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (gain a x w)
  have ht := hf (fun i => U *ᵥ w i)
  rw [get_rotate,pay_rotate,he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (nuc_mul (polar_repeat (J := J) (flip hu)) _) hs)

end LogRank.SwapDual
