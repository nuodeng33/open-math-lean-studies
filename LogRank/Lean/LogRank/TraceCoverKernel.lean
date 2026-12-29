module

public import LogRank.TraceCoverSquare

/-! A rank bound for a lower approximation of the Gaussian kernel with the original diagonal factors retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

variable [Fintype I] {p : X → ℝ} {w : X → I → ℝ}

theorem increase {A B : Matrix X X ℝ} (ha : A.PosSemidef) (hb : (B-A).PosSemidef) :
    (B.map Real.exp - A.map Real.exp).PosSemidef := by
  have h := (Angle.exp_pos ha).hadamard (trunc_diff hb 1)
  convert h using 1
  ext i j
  rw [hadamard_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.map_apply,
    Matrix.map_apply,Matrix.map_apply,Matrix.sub_apply,trunc_entry,Matrix.sub_apply]
  simp only [truncExp,sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [mul_sub,mul_one,← Real.exp_add,add_sub_cancel]

def shortGram (p : X → ℝ) (z : X → Z → ℝ) (w : X → I → ℝ) (t : ℝ) (d : ℕ) :=
  (vecMulVec (damp p z t) (damp p z t)).hadamard (truncForm d (base t w))

theorem rank (p : X → ℝ) (z : X → Z → ℝ) (w : X → I → ℝ) (t : ℝ) (d : ℕ) :
    (shortGram p z w t d).rank ≤ (Fintype.card I+1)^d :=
  (weighted_rank _ _).trans (rank_trunc _ _ _)

theorem lower (p : X → ℝ) (ht : 0 ≤ t) (h : (base t z - base t w).PosSemidef) (d : ℕ) :
    (squareAt p (kernel t z) - shortGram p z w t d).PosSemidef := by
  have hh := (increase (base_psd ht w) h).add (trunc_diff (base_psd ht w) d)
  rw [sub_add_sub_cancel] at hh
  have he := (outer (damp p z t)).hadamard hh
  convert he using 1
  ext i j
  simp only [Matrix.sub_apply,shortGram,damp,hadamard_apply,vecMulVec_apply,base_entry,
    Matrix.map_apply,squareAt,kernel,Matrix.of_apply,g_split]
  ring

omit [Fintype X] in
theorem diagonal (hp : ∀ i, 0 ≤ p i) (z : X → Z → ℝ) (w : X → I → ℝ)
    (t : ℝ) (d : ℕ) (i : X) :
    shortGram p z w t d i i =
    p i * (truncExp d (t*(w i ⬝ᵥ w i))/exp (t*(z i ⬝ᵥ z i))) := by
  rw [shortGram,hadamard_apply,vecMulVec_apply,trunc_entry,base_entry]
  unfold damp
  rw [← sq,mul_pow,sq_sqrt (hp i),sq,← Real.exp_add,
    show -t/2 * (z i ⬝ᵥ z i) + -t/2 * (z i ⬝ᵥ z i) = -(t*(z i ⬝ᵥ z i)) by ring,
    Real.exp_neg]
  ring

end LogRank.TraceCover
