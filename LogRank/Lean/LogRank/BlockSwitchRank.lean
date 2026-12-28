module

public import LogRank.BlockTwist
public import LogRank.LabelChange

/-! Rank and depth of the board with one auxiliary bit per party
and arbitrary local output changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open LogRankConjecture
variable {n m : ℕ}

private def original (B : Board n) (x y : TwistInput n) := relation B x.1 y.1

private def mask (u v : TwistInput n → Bool) (x y : TwistInput n) :=
  ((x.2 && y.2) ^^ u x) ^^ v y

private theorem mask_rank (u v : TwistInput n → Bool) :
    (bitMatrix (mask u v)).rank ≤ 4 := by
  let f (a b : Bool × Bool) := ((a.1 && b.1) ^^ a.2) ^^ b.2
  apply (rank_pullInputs f (fun x => (x.2,u x)) (fun y => (y.2,v y))).trans
  exact (Matrix.rank_le_card_height _).trans (by simp)

private theorem mask_apply (B : Board n) (u v : TwistInput n → Bool) :
    changeBy (original B) (mask u v) = twist B u v := by
  funext x y
  simp only [changeBy,original,mask,twist,Bool.xor_assoc]

private theorem mask_undo (B : Board n) (u v : TwistInput n → Bool) :
    changeBy (twist B u v) (mask u v) = original B := by
  rw [← mask_apply]
  funext x y
  simp [changeBy]

theorem twist_rank (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) :
    2^(2*m-4) ≤ (commMatrix (twist B u v)).rank ∧
      (commMatrix (twist B u v)).rank ≤ 2^(131328*m+4) := by
  obtain ⟨hl,hu⟩ := (board_bounds B hn hm).1
  have lo : 4^m ≤ (bitMatrix (original B)).rank :=
    hl.trans (rank_pullInputs (original B) (fun x => (x,false)) (fun y => (y,false)))
  have hi : (bitMatrix (original B)).rank ≤ 2^(131328*m) :=
    (rank_pullInputs (relation B) Prod.fst Prod.fst).trans hu
  rw [matrix_eq]
  constructor
  · have he := change_cap (f := twist B u v) (g := mask u v) le_rfl (mask_rank u v)
    rw [mask_undo] at he
    have h₁ : 4^m = 2^(2*m-4)*16 := by
      rw [show (16:ℕ) = 2^4 by decide,← pow_add,Nat.sub_add_cancel
        (show 4 ≤ 2*m by omega),pow_mul]
      rfl
    rw [h₁] at lo
    omega
  · have he := change_rank (original B) (mask u v)
    rw [mask_apply] at he
    have ht := he.trans (Nat.add_le_add (Nat.add_le_add hi (mask_rank u v))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hi) (mask_rank u v)))
    rw [pow_add]
    have hp : 0 < 2^(131328*m) := by positivity
    omega

theorem twist_depth (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) :
    m*m ≤ detCommComplexity (twist B u v) + 3 ∧
      detCommComplexity (twist B u v) ≤ 8192*m*m+2 := by
  constructor
  · have he := expensive_both B hn hm u v false ((computes_min _).covers false)
    rw [show (8:ℕ) = 2^3 by decide,← pow_add,Nat.add_comm 3] at he
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp he
  · suffices detCommComplexity (twist B u v) ≤ (2*n*n+1)+1 by
      apply this.trans_eq
      rw [hn]
      ring
    apply Computes.cost_le
    apply computes_direct
    rw [pow_succ,pow_mul _ (2*n),pow_mul _ 2]
    simp [TwistInput,Square,Letter]

end LogRank.BlockLift
