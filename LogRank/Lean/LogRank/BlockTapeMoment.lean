module

public import LogRank.BlockTapeDelay

/-! The exponential moment of the first hitting time is bounded uniformly
in the number of chunks, including lines with no hit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset Signal Grid
open scoped Classical
variable {n k : ℕ}

private theorem tape_prepend (hn : 0 < n) (S : Finset (Fin n)) (hs : n ≤ 64*S.card)
    (w : TapeLine n k) :
    avg (fun z : TapeChunk n => (4:ℝ) ^ tapeDelay S (Fin.cons z w)) ≤
      (1/4) * 4 ^ tapeDelay S w + 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g (z : TapeChunk n) := if tapeDry S z then (1:ℝ) else 0
  have hi (z : TapeChunk n) : (4:ℝ) ^ tapeDelay S (Fin.cons z w) ≤
      (4 ^ tapeDelay S w * 4) * g z + 1 := by
    rw [tapeDelay_cons]
    unfold g
    split
    · rw [pow_succ, mul_one]
      exact le_add_of_nonneg_right zero_le_one
    rw [pow_zero, mul_zero, zero_add]
  apply (avg_le hi).trans
  rw [avg_affine]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left (tape_miss hn S hs)
    (by positivity : (0:ℝ) ≤ 4 ^ tapeDelay S w * 4)).trans
  exact le_of_eq (by ring)

theorem tape_moment (hn : 0 < n) (S : Finset (Fin n)) (hs : n ≤ 64*S.card) (k : ℕ) :
    avg (fun w : TapeLine n k => (4:ℝ) ^ tapeDelay S w) ≤ 3/2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  induction k with
  | zero => simp only [tapeDelay, pow_zero, avg_const]; norm_num
  | succ k ih =>
    rw [avg_cons]
    apply (avg_le (fun w : TapeLine n k => tape_prepend hn S hs w)).trans
    rw [avg_affine]
    linarith only [ih]

abbrev TapeBoard (n : ℕ) := Fin n → TapeLine n n

theorem board_moment (hn : 0 < n) (S : Finset (Fin n)) (hs : n ≤ 64*S.card) :
    avg (fun w : TapeBoard n => (4:ℝ) ^ (∑ j, tapeDelay S (w j))) ≤ (3/2)^n := by
  let g (v : TapeLine n n) := (4:ℝ) ^ tapeDelay S v
  have hp : 0 ≤ avg g :=
    div_nonneg (sum_nonneg fun _ _ => by unfold g; positivity) (by positivity)
  apply le_trans _ (pow_le_pow_left₀ hp (tape_moment hn S hs n) n)
  simp only [avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow,
    Fintype.sum_pow, prod_pow_eq_pow_sum, g]
  exact le_rfl

end LogRank.BlockLift
