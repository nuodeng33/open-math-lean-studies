module

public import LogRank.ExponentialTail

/-! Explicit rank bookkeeping for finite Taylor polynomials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def rawProduct (z : X → Z → ℝ) (k : ℕ) : Matrix X (Fin k → Z) ℝ :=
  Matrix.of fun x a => ∏ i, z x (a i)

def base (t : ℝ) (z : X → Z → ℝ) := t • (Matrix.of z * (Matrix.of z)ᵀ)

omit [Fintype X] in
theorem base_entry (t : ℝ) (z : X → Z → ℝ) (i j : X) :
    base t z i j = t * (z i ⬝ᵥ z j) := rfl

omit [Fintype X] in
theorem base_psd (ht : 0 ≤ t) (z : X → Z → ℝ) : (base t z).PosSemidef := by
  simpa only [base,transpose_transpose] using (transpose_pos (Matrix.of z)ᵀ).smul ht

omit [Fintype X] in
theorem raw_product (t : ℝ) (z : X → Z → ℝ) (k : ℕ) :
    -(term (base t z) k) =
      ((-((k.factorial:ℝ)⁻¹)*t^k) • rawProduct z k) * (rawProduct z k)ᵀ := by
  ext i j
  rw [Matrix.neg_apply,term,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    base_entry,mul_pow,dotProduct,Fintype.sum_pow,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply]
  simp only [rawProduct,Matrix.of_apply,transpose_apply,Finset.prod_mul_distrib]
  ring

theorem price_rank (t : ℝ) (z : X → Z → ℝ) (k : ℕ) :
    (-(term (base t z) k)).rank ≤ Fintype.card Z ^ k := by
  rw [raw_product]
  apply (rank_mul_le_left _ _).trans
  apply (rank_le_card_width _).trans
  simp

theorem rank_trunc (t : ℝ) (z : X → Z → ℝ) (d : ℕ) :
    (truncForm d (base t z)).rank ≤ (Fintype.card Z+1)^d := by
  induction d with
  | zero => simp [truncForm]
  | succ d ih =>
    rw [truncForm,sum_range_succ,← sub_neg_eq_add,pow_succ]
    apply (rank_sub _ _).trans
    by_cases hd : d = 0
    · subst d
      simpa [truncForm] using (price_rank t z 0).trans (show Fintype.card Z ^ 0 ≤ Fintype.card Z+1 by simp)
    have hs := Nat.add_le_add_left (price_rank t z d) (truncForm d (base t z)).rank
    apply hs.trans
    rw [Nat.mul_add,Nat.mul_one,add_comm]
    refine Nat.add_le_add ?_ ih
    by_cases h : Fintype.card Z = 0
    · simp [h,zero_pow hd]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) d).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))

theorem weighted_rank (z : X → ℝ) (A : Matrix X X ℝ) :
    ((vecMulVec z z).hadamard A).rank ≤ A.rank := by
  classical
  have hh : (vecMulVec z z).hadamard A = diagonal z * A * diagonal z := by
    ext i j
    rw [hadamard_apply,vecMulVec_apply,mul_diagonal,diagonal_mul]
    ring
  rw [hh]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end LogRank.Angle
