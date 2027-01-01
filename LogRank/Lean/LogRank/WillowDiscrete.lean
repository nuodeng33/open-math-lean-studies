module

public import LogRank.WillowPieces

/-! A local price estimate gives a bit protocol on the original input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

private theorem total_bound (hb : 2^40 ≤ B) (hr : r+1 ≤ 2^(B^3)) :
    SignTest.total 1 ((B^(energy n+42)+1)+(B^(energy n+42)+1)) r ≤ B^(output n) := by
  have hB : 0 < B := by omega
  have hx : height r ≤ 2*B^3 := by
    have ht := height_mono ((Nat.le_add_right r 1).trans hr)
    change height r ≤ Nat.log 2 (2^(B^3))+1 at ht
    rw [Nat.log_pow (by decide)] at ht
    have h₀ : 0 < B^3 := Nat.pow_pos hB
    omega
  have hp : B^3 ≤ B^(energy n+42) := Nat.pow_le_pow_right hB (by omega)
  have hB' : 128 ≤ B^(energy n+42) :=
    (by omega : 128 ≤ B).trans (Nat.le_self_pow (by omega) _)
  have hz : SignTest.perStep 1 ((B^(energy n+42)+1)+(B^(energy n+42)+1)) (height r) ≤
      300*B^(energy n+42) := by
    unfold SignTest.perStep
    omega
  have hw := Nat.mul_le_mul hx hz
  rw [mul_mul_mul_comm,← pow_add] at hw
  have hg : 0 < B^(3+(energy n+42)) := Nat.pow_pos hB
  have hc : 3+(energy n+42)+1 ≤ output n := by
    unfold energy output
    nlinarith only [Nat.zero_le n]
  apply le_trans _ (Nat.pow_le_pow_right hB hc)
  rw [pow_succ' B (3+(energy n+42)),SignTest.total]
  apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 604 ≤ B))
  omega

/-- A single shared rank limit and any price available on all genuine subtables. -/
theorem discrete [Fintype X] [Fintype Y] (h : Plan n p s B k L c) (hwid : Span n B L W)
    (hi : Grade.RillCap.Inverse n) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^W)
    (hp : Affordable f A) (hA : |A| ≤ (B:ℝ)^(RillRun.first n p)) :
    detCommComplexity f ≤ B^(output n) := by
  have he := every h hwid hi hf hr hp hA
  have hsize : (bitMatrix f).rank ≤ 2^(height r)+1 := by
    rw [matrix_eq] at hf
    exact hf.trans ((lt_two_height r).le.trans (Nat.le_succ _))
  exact (CanopyEasy.restricted_levels (by decide : 0 < 1) _ (height r)
    X Y f he hsize).cost_le.trans (total_bound (Ribbon.high h.toParameters) (hwid.small_rank hr))

end LogRank.Willow
