module

public import LogRank.AsymScale
public import LogRank.AsymRect

/-! An explicit two-parameter family of unconditional rectangle bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

set_option exponentiation.threshold 4000

/-- Pick the side costs by trading a against the number of reductions n.
It suffices to take m just large enough for 2*n+2 and for a/n. -/
theorem sizes (hn : 1 ≤ n) (ha : n ≤ a) (hm : 1 ≤ m)
    (ha' : a ≤ m*n) (hs : 2*n+2 ≤ 2^m) (hr : r+1 ≤ 2^(a*n)) :
    Blocks (2^(530000*(a+m))) (2^(1140000*(m*n))) r := by
  obtain ⟨k,b,h,hlo,hhi⟩ := capacity_of_lengths hn ha hm ha' hs
  have he : r+1 ≤ b^n := hr.trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hlo _)
  intro X Y _ _ _ _ f hf
  refine Blocks.mono (b := b^1029+3) (B := ((2^(512*m))^n)^2210+1)
    (r := r) (s := r) (c := 2^(530000*(a+m))) (C := 2^(1140000*(m*n)))
    (rectangles h he) ?_ ?_ le_rfl f hf
  · have ht : 3 ≤ b^1029 := (show 3 ≤ b from le_trans (by decide) h.support.big).trans
      (Nat.le_self_pow (by decide) _)
    apply (show b^1029+3 ≤ 2*b^1029 by omega).trans
    apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hhi 1029)).trans
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 1 ≤ ((2^(512*m))^n)^2210 := Nat.one_le_pow _ _ (by positivity)
  apply (show ((2^(512*m))^n)^2210+1 ≤ 2*((2^(512*m))^n)^2210 by omega).trans
  rw [← pow_mul,← pow_mul,← pow_succ',← mul_assoc (512*m) n, mul_assoc 512 m n]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LogRank.Asym
