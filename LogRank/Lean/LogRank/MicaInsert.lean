module

public import LogRank.MicaPower

/-! The full sum of one-slot insertions is controlled by a single covariance increment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

def insertOp (A D : Matrix I I ℝ) : (n : ℕ) → Matrix (Tape I n) (Tape I n) ℝ
  | 0 => 0
  | n+1 => link (prependSlot I n) D (factor A n) + link (prependSlot I n) A (insertOp A D n)

omit [Fintype I] in
theorem insert_pos (ha : A.PosSemidef) (hd : D.PosSemidef) (n : ℕ) :
    (insertOp A D n).PosSemidef := by
  induction n with
  | zero => exact PosSemidef.zero
  | succ n ih =>
    rw [insertOp]
    exact (link_pos hd (factor_pos ha n)).add (link_pos ha ih)

omit [Fintype I] in
theorem inserted (ha : A.PosSemidef) (hb : B.PosSemidef) (hd : D.PosSemidef)
    (hc : 0 ≤ c) (hs : (B-A-c • D).PosSemidef) (n : ℕ) :
    (factor B n - factor A n - c • insertOp A D n).PosSemidef := by
  have hba : (B-A).PosSemidef := by
    simpa only [sub_add_cancel] using hs.add (hd.smul hc)
  induction n with
  | zero =>
    rw [factor_nil,factor_nil,insertOp,smul_zero,sub_self,sub_zero]
    exact PosSemidef.zero
  | succ n ih =>
    let e := prependSlot I n
    have hh := ((link_pos hba (factor_mono ha hb hba n)).add
      (link_pos hs (factor_pos ha n))).add (link_pos ha ih)
    rw [factor_succ,factor_succ,insertOp]
    convert hh using 1
    ext i j
    obtain ⟨w,rfl⟩ := e.surjective j
    simp only [e,Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,link_entry]
    ring

end LogRank.Mica
