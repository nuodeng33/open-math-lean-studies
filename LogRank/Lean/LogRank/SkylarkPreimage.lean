module

public import LogRank.SkylarkNoise

/-! An explicit right factor for the full matrix, including the direction supported at the very top. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Amber (old)
variable {w : Coef (Aux Z d) d} {hd : 1 ≤ d}

theorem pure (hd : 1 ≤ d) (hz : v (empty Z d) = 0) (a : Coef Z d) (b : ℝ) :
    kernel (inject d (old Z (Key Z d)) *ᵥ v) * suffix hd a b =
      vecMulVec (inject d (old Z (Key Z d)) *ᵥ (up Z d *ᵥ v)) a := by
  rw [suffix,Matrix.mul_add,mul_vecMulVec,empty_column ((old_zero _ _).trans hz),
    Matrix.mul_smul,kernel_inject,Matrix.mul_assoc _ _ (signs _ _ _),
    separate,Matrix.mul_zero,smul_zero,add_zero,mulVec_mulVec,up_inject,mulVec_mulVec]

theorem preimage (hb : 0 < b) (hz : v (empty Z d) = 0)
    (hw : w (empty (Aux Z d) d) = 0) (ht : kernel w * signs Z (Key Z d) hd =
      inject d (old Z (Key Z d)) * B)
    (he : H = vecMulVec (up Z d *ᵥ v) a + B) :
    let e := old Z (Key Z d)
    kernel (blend (inject d e *ᵥ v) w b) * suffix hd a b = output e H a w b := by
  intro e
  unfold e
  rw [blend,kernel_linear,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,pure hd hz,
    suffix_apply hd hw ht,output,he,Matrix.mul_add,mul_vecMulVec,
    smul_add,smul_add,smul_smul,show (1/(2*b))*b=1/2 by field_simp,add_assoc,
    add_comm ((1/2:ℝ) • (inject _ _ * B)),← add_assoc]

end LogRank.Skylark
