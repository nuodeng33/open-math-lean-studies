module

public import LogRank.FlipTestOverlap

/-! Obtain the robust square on distinct original inputs from a single color-cover lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Bool}

def bits (a : ℕ) := 33*a+58

theorem cover_scale (hr : r ≤ 2^a) :
    2^Nested.price (scale a)*(2*r+1) ≤ 2^bits a := by
  have ht : 2*r+1 ≤ 2^(a+2) := by
    rw [pow_add]
    have := Nat.two_pow_pos a
    omega
  refine (Nat.mul_le_mul_left _ ht).trans_eq ?_
  rw [← pow_add]
  unfold bits Nested.price scale
  congr 1
  omega

/-- A large cover for one color gives one ordered square that works
simultaneously for all smaller admissible lengths and mask alphabets. -/
theorem from_cover (hr : (commMatrix f).rank ≤ r) (hh : r ≤ 2^a)
    (hc : ¬ Covers f c (2^bits a)) :
    ∃ (l : Fin (2^a) ↪ X) (e : Fin (2^a) ↪ Y),
      (∀ i, f (l i) (e i) = c) ∧ Uniform (fun x y => f (l x) (e y)) r :=
  original hr (pairs_of_large fun h => hc (h.mono (cover_scale (hr.trans hh))))

theorem from_cost (hr : (commMatrix f).rank ≤ r) (hh : r ≤ 2^a)
    (hd : (bits a+2)*height (commMatrix f).rank+2 < detCommComplexity f) (c : Bool) :
    ∃ (l : Fin (2^a) ↪ X) (e : Fin (2^a) ↪ Y),
      (∀ i, f (l i) (e i) = c) ∧ Uniform (fun x y => f (l x) (e y)) r := by
  apply from_cover hr hh
  intro hc
  rw [matrix_eq] at hd
  exact hd.not_ge (Panels.one_cover hc).cost_le

open StructureCompetition

theorem from_observed [Finite I] [Nonempty I] {S : I → Set ℝ} {K : Set ℝ} {δ : ℝ}
    (obs : MenuObservation f c S K δ)
    (hr : (commMatrix f).rank ≤ r) (hh : r ≤ 2^a)
    (he : 2*δ < W S K (2^bits a)) :
    ∃ (l : Fin (2^a) ↪ X) (e : Fin (2^a) ↪ Y),
      (∀ i, f (l i) (e i) = c) ∧ Uniform (fun x y => f (l x) (e y)) r :=
  from_cover hr hh (fun hc => he.not_ge (obs.encode (Nat.two_pow_pos _) hc))

end LogRank.FlipTest
