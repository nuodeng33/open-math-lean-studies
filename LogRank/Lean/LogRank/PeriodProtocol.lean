module

public import LogRank.PeriodStrip

/-! Interaction is unrestricted. Each public direction may use an unrelated deterministic protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}

open LogRankConjecture

/-- A polynomial in the bit-length of the real rank and the public derivative cost. -/
def charge (l c : ℕ) :=
  (blockBits (l+1) c + l) + (blockBits (l+1) c + l + c)

theorem Fast.compute [Fintype X] [Nonempty I] (hG : Spread.Binary G)
    (hχ : Signs χ) (hf : Fast f c) (hr : (bitMatrix f).rank ≤ r) :
    Computes f (charge (height r) c) := by
  let g := fun (x : Set.range f) (y : G) => f (representative f x) y
  have hg : Fast g c := hf.rows _
  have hk : (bitMatrix g).rank ≤ r := (rank_pullInputs f _ id).trans hr
  have he (A : Finset (Set.range f)) (ha : A.Nonempty) :
      Block g A univ (blockBits (height r+1) c) := by
    apply large hG hχ hg ha (by positivity)
    apply (ambient_size g A _).trans_lt
    rw [pow_succ]
    have := lt_two_height r
    omega
  have hc := few ((row_card f).trans (Nat.pow_le_pow_right (by decide) hr))
  have hh := (from_block hg hk he).compute (Nat.two_pow_pos _) hc (select_cost _ _) g
    (fun _ h => h)
  have heq : (fun x y => g (Set.rangeFactorization f x) y) = f := by
    funext x y
    exact congrFun (representative_apply f (Set.rangeFactorization f x)) y
  rw [← heq]
  exact hh.pullInputs (Set.rangeFactorization f) id

/-- Duplicated columns and an empty row domain are allowed. -/
theorem binary_protocol [Fintype X] [Fintype Y] (g : X → Spread.Word Y → Bool)
    (hc : ∀ t : Spread.Word Y, detCommComplexity (fun x y => g x y ^^ g x (t+y)) ≤ c) :
    detCommComplexity g ≤ charge (height (commMatrix g).rank) c := by
  have h : Fast g c := fun t => (computes_min _).weaken (hc t)
  exact (Fast.compute (Spread.binary_word Y) (binary_signs Y) h (r := (bitMatrix g).rank)
    le_rfl).cost_le

theorem public_bound [Fintype X] (g : X → Y → Bool) (T : Y → Y) :
    detCommComplexity (fun x y => g x y ^^ g x (T y)) ≤
      detCommComplexity g + detCommComplexity g :=
  (public_change (computes_min g) T).cost_le

end LogRank.Periods
