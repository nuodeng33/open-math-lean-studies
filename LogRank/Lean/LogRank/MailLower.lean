module

public import LogRank.MailVolume
public import LogRank.SpreadLookup

/-! A quadratic-rank lookup table requires square-root cost in the prescribed
order. A symmetric graph gives the same obstruction for either first speaker. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Mail

open LogRankConjecture Contexts.Probes
variable {a b n : ℕ}

/-- Using the optional-pointer table in the opposite orientation keeps
the real rank exactly n squared. All ordinary words occur as inputs. -/
abbrev square (n : ℕ) : Spread.InputR n → Spread.InputL n → Bool :=
  Function.swap (Spread.lookup (n := n))

theorem square_rank (n : ℕ) : (commMatrix (square n)).rank = n*n := by
  unfold square
  rw [matrix_eq,swap_rank,← matrix_eq,Spread.lookup_rank]

theorem square_short (n : ℕ) :
    Computes (square n) (height n + (height (n+1) + 1)) :=
  ((computes_iff _).mpr (Spread.lookup_cost n)).swap

theorem square_volume (h : Reply (square n) a b) : n^n ≤ 2^a * b^n := by
  have hf : Reply (lookup n n) a b :=
    h.pull (fun w : Word n n => fun i => some (w i)) id
  exact lookup_volume hf

private theorem increment (k n : ℕ) : (k+n)*k^n ≤ k*(k+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (k+n.succ)*k^n.succ = (k+n.succ)*k*k^n := by rw [pow_succ]; ring
      _ ≤ (k+n)*(k+1)*k^n :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = (k+n)*k^n*(k+1) := by ring
      _ ≤ k*(k+1)^n*(k+1) := Nat.mul_le_mul_right _ ih
      _ = k*(k+1)^n.succ := by rw [pow_succ,mul_assoc]

private theorem double_le (k : ℕ) (hk : k < n) : 2*k^n ≤ (k+1)^n := by
  by_cases hz : k = 0
  · simp [hz,zero_pow (show n ≠ 0 by omega)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : k*2 ≤ k+n)).trans (increment k n)

private theorem trade (ha : b+a ≤ n) : 2^a*b^n ≤ (b+a)^n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (double_le _ ha)

/-- The volume calculation forces at least n bits in total, even
without accounting for the missing pointer or the coordinate itself. -/
theorem square_bound (h : Reply (square n) a b) : n ≤ a+b := by
  by_contra! hn
  exact ((square_volume h).trans (trade (by omega))).not_gt
    (Nat.pow_lt_pow_left (by omega) (by omega))

/-- The lower estimate is available at every rank cap, without a growth
condition on that cap. -/
theorem lower (r : ℕ) :
    (commMatrix (square r.sqrt)).rank ≤ r ∧
    Computes (square r.sqrt) (height r.sqrt + (height (r.sqrt+1) + 1)) ∧
    ∀ a b, Reply (square r.sqrt) a b → r.sqrt ≤ a+b :=
  ⟨(square_rank _).trans_le (Nat.sqrt_le r),square_short _,fun _ _ => square_bound⟩

abbrev mirror (n : ℕ) : Point n (2*n) → Point n (2*n) → Bool := graph

theorem mirror_bound (h : Reply (mirror n) a b) : n ≤ a ∨ n ≤ b := by
  have ht := h.pull (node false) (fun p : Probe n (2*n) => probe false p.1 p.2)
  have he :
      (fun w : Word n (2*n) => fun p : Probe n (2*n) =>
        mirror n (node false w) (probe false p.1 p.2)) = lookup n (2*n) :=
    funext fun w => funext fun p => answer false w p.1 p.2
  rw [he] at ht
  exact lookup_dichotomy ht

theorem mirror_lower (n : ℕ) [NeZero n] :
    (commMatrix (mirror n)).rank ≤ 8*n^2+3 ∧
    Computes (mirror n) (bits n (2*n)) ∧
    ∀ a b, Reply (mirror n) a b ∨ Reply (Function.swap (mirror n)) a b →
      n ≤ a ∨ n ≤ b := by
  have hr : (commMatrix (mirror n)).rank ≤ 8*n^2+3 :=
    (rank_graph n (2*n)).trans (by apply le_of_eq; ring)
  refine ⟨hr,short _ _,fun a b h => ?_⟩
  have hs : Function.swap (mirror n) = mirror n :=
    funext fun x => funext fun y => symmetric y x
  rw [hs] at h
  exact mirror_bound (h.elim id id)

end LogRank.Mail
