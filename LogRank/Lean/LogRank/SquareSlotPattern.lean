module

public import LogRank.SquareSlotLink

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

/-- Each output is used by the left argument, the right argument, or both. -/
inductive Pattern : ℕ → Type where
| nil : Pattern 0
| left {n : ℕ} : Pattern n → Pattern (n+1)
| right {n : ℕ} : Pattern n → Pattern (n+1)
| share {n : ℕ} : Pattern n → Pattern (n+1)

namespace Pattern

variable {n : ℕ}

def branch (n : ℕ) : Pattern n ⊕ Pattern n ⊕ Pattern n ≃ Pattern (n+1) where
  toFun
    | .inl p => .left p
    | .inr (.inl p) => .right p
    | .inr (.inr p) => .share p
  invFun
    | .left p => .inl p
    | .right p => .inr (.inl p)
    | .share p => .inr (.inr p)
  left_inv x := by rcases x with a | (b | c) <;> rfl
  right_inv x := by cases x <;> rfl

instance : Unique (Pattern 0) := ⟨⟨.nil⟩,by intro a; cases a; rfl⟩

instance finitePattern : (m : ℕ) → Fintype (Pattern m)
  | 0 => Fintype.ofSubsingleton nil
  | m+1 => by
    letI := finitePattern m
    exact Fintype.ofEquiv _ (branch m)

theorem partition (f : Pattern (n+1) → ℝ) :
    ∑ p, f p = (∑ p, f (.left p)) + (∑ p, f (.right p)) + (∑ p, f (.share p)) := by
  rw [← (branch n).sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
  rfl

theorem count (n : ℕ) : Fintype.card (Pattern n) = 3^n := by
  induction n with
  | zero => rw [Fintype.card_unique,pow_zero]
  | succ n ih =>
    rw [← Fintype.card_congr (branch n),Fintype.card_sum,Fintype.card_sum,ih,pow_succ]
    omega

def l : {n : ℕ} → Pattern n → ℕ
  | _, .nil => 0
  | _, .left p => p.l+1
  | _, .right p => p.l
  | _, .share p => p.l+1

def r : {n : ℕ} → Pattern n → ℕ
  | _, .nil => 0
  | _, .left p => p.r
  | _, .right p => p.r+1
  | _, .share p => p.r+1

theorem limits (p : Pattern n) : p.l ≤ n ∧ p.r ≤ n ∧ n ≤ p.l + p.r := by
  induction p <;> simp only [l,r] <;> omega

end Pattern

variable {n a b : ℕ} {I : Type}

abbrev PairTape (I : Type) (a b : ℕ) := Tape I a × Tape I b

def packL (I : Type) (a b : ℕ) : I × PairTape I a b ≃ PairTape I (a+1) b :=
  (Equiv.prodAssoc I (Tape I a) (Tape I b)).symm.trans
    (Equiv.prodCongr (prependSlot I a) (Equiv.refl _))

def packR (I : Type) (a b : ℕ) : I × PairTape I a b ≃ PairTape I a (b+1) where
  toFun x := (x.2.1, Match.cons x.1 x.2.2)
  invFun y := (y.2 0,y.1,Match.tail y.2)
  left_inv x := by simp [Match.tail_cons,Match.cons_zero]
  right_inv y := by simp [Match.cons_tail]

def packS (I : Type) (a b : ℕ) : (I × I) × PairTape I a b ≃ PairTape I (a+1) (b+1) where
  toFun x := (Match.cons x.1.1 x.2.1, Match.cons x.1.2 x.2.2)
  invFun y := ((y.1 0,y.2 0),Match.tail y.1, Match.tail y.2)
  left_inv x := by simp [Match.tail_cons,Match.cons_zero]
  right_inv y := by simp [Match.cons_tail]

/-- Tensor action for one assignment of the output slots. -/
def Pattern.body (U : Matrix I I ℝ) (T : Matrix I (I × I) ℝ) :
    {n : ℕ} → (p : Pattern n) → Matrix (Tape I n) (PairTape I p.l p.r) ℝ
  | _, .nil => Matrix.of fun _ _ => 1
  | _, .left p => link (packL I p.l p.r) U (p.body U T)
  | _, .right p => link (packR I p.l p.r) U (p.body U T)
  | _, .share p => link (packS I p.l p.r) T (p.body U T)

end LogRank.Square
