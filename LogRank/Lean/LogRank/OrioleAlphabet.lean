module

public import LogRank.OrioleInitial
public import LogRank.OrioleIteration

/-! Bound the total alphabet and the cumulative selection losses over all full passes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


def Ready {X Y : Type} [Fintype Y] (n r B : ℕ) (f : X → Y → Bool) : Prop :=
  2^40 ≤ B ∧ r+1 ≤ 2^(B^3) ∧
    ∃ (Z : Type) (_inst : Fintype Z) (d : ℕ) (z : X → Z → ℝ) (P : X → Finset Y),
      d ≤ B ∧ Fintype.card Z ≤ 2^(B^6) ∧
      (∀ x, en (z x) ≤ (B:ℝ)^(energy n)) ∧
      (∀ x, Fintype.card Y ≤ 2^(B^(energy n+38))*(P x).card) ∧
      ∀ x, ∀ y ∈ P x, Represents f z B 10 d x y

namespace Plan

variable (h : Plan z₀ n p s B k c)
include h

theorem letters (hj : j ≤ rounds n*p) :
    RillRun.charge n B j * (grades n^j*k) ≤ B^5 := by
  have hk : k ≤ B := by have := h.cap;omega
  have hn := h.large
  have hg := grades_large hn
  have hs : (2*n^2*grades n)^j ≤ B := (Nat.pow_le_pow_right (by positivity) hj).trans h.wide
  apply le_trans _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left (B^3) hk) hs |>.trans_eq (by rw [← pow_succ,← pow_succ]))
  rw [RillRun.charge,mul_pow (2*n^2) (grades n)]
  exact le_of_eq (by ring)

theorem alphabet (hj : j ≤ rounds n*p)
    (hd : d ≤ B^(RillRun.charge n B j*(grades n^j*k))) : d ≤ 2^(B^6) := by
  apply hd.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul,show B^6 = B*B^5 by rw [pow_succ']]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (h.letters hj))

theorem small_rank (hr : r+1 ≤ B^k) : r+1 ≤ 2^(B^3) := by
  have hb := h.toParameters.lo
  have hk : k ≤ B := by have := h.cap;omega
  apply hr.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B))

variable [Fintype Y] [Nonempty Y]

theorem marks {U : X → Finset Y}
    (hj : j ≤ rounds n*p) (ht : Ribbon.Counts (B^tally n) (2*k*j) (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(B^(energy n+38))*(U i).card := by
  have hx := (ht i).2.2
  rw [card_univ] at hx
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.calls hj))
    (by positivity : 0 ≤ ((↑(B^tally n):ℝ))^131)
  have hh := hx.trans he
  rw [Nat.cast_pow,← pow_mul,← pow_succ'] at hh
  have hb := h.toParameters.lo
  have hc := hh.trans (Rounds.budget_log hb (tally_bounds n).2)
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hc
  exact_mod_cast hc

end Plan

end LogRank.Oriole
