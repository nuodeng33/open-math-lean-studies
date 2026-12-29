module

public import LogRank.AbundantBalance

/-! A rectangle discrepancy bound with an explicit one-sided penalty. Each colour can have an arbitrary positive rectangle representation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

open Spectrum

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def Even (f : X → Y → Bool) (h t : ℕ) :=
  ∀ (U : Finset X) (V : Finset Y), Fintype.card X*Fintype.card Y ≤ 2^h*(U.card*V.card) →
    ∀ w, U.card*V.card ≤ t*misses f U V w

omit [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] in
theorem Spread.even {S U : Finset X} {T V : Finset Y} (hh : Spread f S T (q+h) t)
    (hs : U ⊆ S) (ht : V ⊆ T) (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card)
    (hu : U.Nonempty) (hv : V.Nonempty) : Even (block f U V) h t := by
  intro A B ha w
  rw [Fintype.card_coe,Fintype.card_coe] at ha
  have ha' : U.card*V.card ≤ 2^h*((ambient A).card*(ambient B).card) := by simpa using ha
  have hx' := SignTest.side (card_pos.mpr hv) ha' (card_le_card (Sparse.ambient_subset B))
  have hy' := SignTest.side (card_pos.mpr hu)
    (show V.card*U.card ≤ 2^h*((ambient B).card*(ambient A).card) by
      rwa [Nat.mul_comm V.card,Nat.mul_comm (ambient B).card]) (card_le_card (Sparse.ambient_subset A))
  have he := hh _ ((Sparse.ambient_subset A).trans hs) _ ((Sparse.ambient_subset B).trans ht)
    (chain hx hx') (chain hy hy') w
  rwa [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card] at he

theorem Even.rect (hh : Even f h t) (w : Bool) (A : Finset X) (B : Finset Y) :
    (2:ℝ)^h*box (weight f t 0 w) A B < (Fintype.card X:ℝ)*Fintype.card Y := by
  rw [weight_sum,Nat.cast_zero,zero_add,one_mul]
  by_cases hz : Fintype.card X*Fintype.card Y ≤ 2^h*(A.card*B.card)
  · have he : (A.card:ℝ)*B.card ≤ t*(misses f A B w:ℝ) := by exact_mod_cast hh A B hz w
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)).trans_lt (by positivity)
  apply lt_of_le_of_lt _ (show (2:ℝ)^h*(A.card*B.card:ℝ) <
    (Fintype.card X:ℝ)*Fintype.card Y by exact_mod_cast lt_of_not_ge hz)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end LogRank.Abundant
