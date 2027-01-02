module

public import LogRank.MicaSlab
public import LogRank.BrookBand
public import LogRank.BrookChainRotate

/-! The turned multiplication estimate is additive over independent Hankel blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

/-- The adjoint frame inequality on the distinguished input. -/
def Rotation (V : Matrix I J ℝ) (M : Matrix I (I × I) ℝ) : Prop :=
  ∀ x, en ((Exchange.turn (Vᵀ * M))ᵀ *ᵥ x) ≤ 8 * en (Vᵀ *ᵥ x)

theorem turn_sq (V : Matrix I J ℝ) (M : Matrix I (I × I) ℝ) (x : I → ℝ) :
    en ((Exchange.turn (Vᵀ * M))ᵀ *ᵥ x) =
      ∑ k, en (Vᵀ *ᵥ (Exchange.slices M k)ᵀ *ᵥ x) := by
  have he (k) : Exchange.slices (Vᵀ * M) k = Exchange.slices M k * V := by
    ext o p
    simp only [Exchange.slices, Matrix.of_apply, Matrix.mul_apply, transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← Exchange.slices_right]
  simp only [he,transpose_mul,← mulVec_mulVec]

theorem Rotation.of_factor {V : Matrix I J ℝ} {M : Matrix I (I × I) ℝ}
    {T : Matrix J (I × J) ℝ} (he : Exchange.turn (Vᵀ * M) = V * T)
    (ht : Cost T 8) : Rotation V M := by
  intro x
  rw [he,transpose_mul,← mulVec_mulVec]
  exact ht.transp (by norm_num) _

theorem kernel_turn (hv : central v) :
    Exchange.turn ((kernel v)ᵀ * product Z d) =
      kernel v * (Sobolev.join Z d * kronecker (Exchange.support Z d) (1 : Op Z d)) := by
  have he := weighted_turn (A := 1) (H := 1) (C := 1) (B := kernel v) hv
    (Matrix.mul_one _).symm
  have hk : kronecker (1 : Op Z d) (1 : Op Z d) = 1 := by
    rw [Matrix.kronecker,one_kronecker_one]
  rw [hk,Matrix.mul_one,transpose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc] at he
  exact he

theorem kernel_rotation (hv : central v) : Rotation (kernel v) (product Z d) := by
  apply Rotation.of_factor (kernel_turn hv)
  have hs : Cost (kronecker (Exchange.support Z d) (1 : Op Z d)) (1*1) :=
    (Exchange.support_short Z d).kron (by intro x; rw [one_mulVec,one_mul]) zero_le_one
  simpa only [mul_one] using join_cost.comp hs (by norm_num : (0:ℝ) ≤ 8)

theorem Rotation.slab {U : X → Matrix I J ℝ} {M : Matrix I (I × I) ℝ}
    {z : Fin n → X} (h : ∀ k, Rotation (U (z k)) M) (c : ℝ) :
    Rotation (Mica.slab U z c) M := by
  intro x
  rw [turn_sq,Mica.slab_sq]
  simp only [Mica.slab_sq]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum,← turn_sq]
  exact (mul_le_mul_of_nonneg_left (h k x) (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)

theorem slab_phi (z : Fin n → Coef Z d) (c : ℝ) (hz : ∀ k, central (z k))
    (x : Coef Z d) :
    let V := Mica.slab kernel z c
    ∑ k, en (Vᵀ *ᵥ (Exchange.slices (product Z d) k)ᵀ *ᵥ x) ≤ 8 * en (Vᵀ *ᵥ x) := by
  intro V
  rw [← turn_sq]
  exact Rotation.slab (U := kernel) (z := z) (fun k => kernel_rotation (hz k)) c x

end LogRank.Helio
