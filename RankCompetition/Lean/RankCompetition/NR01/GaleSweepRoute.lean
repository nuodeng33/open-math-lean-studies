module

public import RankCompetition.NR01.GaleFlagWitness
public import RankCompetition.NR01.GaleCount

/-!
A finite word in a five-regular graph. The two event masks encode both orientations of each signed cut. The closing edge is part of the word.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

structure Board where
  size : ℕ
  tile : ℕ → ℕ
  move : ℕ → ℕ → ℕ
  first : ℕ → ℕ
  last : ℕ → ℕ
  limit : size ≤ 30
  xbound : ∀ i < size, tile i < 2^9
  fbound : ∀ m, first m < 2^192
  lbound : ∀ m, last m < 2^192

variable (E : Board) (L : ℕ) (X : ℕ → ℕ)

def united (i j : ℕ) := E.tile i ||| E.tile j
def lhs (i : ℕ) := E.first (united E (X i) (X (i+1)))
def rhs (i : ℕ) := E.last (united E (X i) (X (i+1)))

def Written (q : ℕ) : Prop :=
  (∀ i < L, get 9 q (2*i) = E.tile (X i)) ∧
  (∀ i < L, get 9 q (2*i+1) = Flag.dualMask (E.tile (X i)) (E.tile (X (i+1))))

structure Route : Prop where
  low : 25 ≤ L
  high : L ≤ E.size
  valid : ∀ i < L, X i < E.size
  inj : ∀ i < L, ∀ j < L, X i = X j → i = j
  final : X L = X 0
  go : ∀ i < L, ∃ k < 5, E.move (X i) k = X (i+1)
  carry : ∀ i < L, ∀ r, (E.last (E.tile (X i))).testBit r → (rhs E X i).testBit r
  signs : ∀ i j k l r, i < j → j < k → k < l → l < L →
    (lhs E X i).testBit r → (rhs E X j).testBit r →
    (lhs E X k).testBit r → (rhs E X l).testBit r → False
  endTest : ∀ q, Written E L X q → ∀ h, Flag.witness q L h = false

variable {E L X}

theorem Route.bound (H : Route E L X) {i : ℕ} (hi : i < L) : X i < 32 :=
  lt_of_lt_of_le (H.valid i hi) (E.limit.trans (by decide))

theorem Route.code (H : Route E L X) {i : ℕ} (hi : i ≤ L) : E.tile (X i) < 2^9 := by
  rcases hi.eq_or_lt with h|h
  · rw [h,H.final]
    exact E.xbound _ (H.valid 0 (by have := H.low;omega))
  exact E.xbound _ (H.valid i h)

theorem Route.face (H : Route E L X) {i : ℕ} (hi : i < L) :
    Flag.dualMask (E.tile (X i)) (E.tile (X (i+1))) < 2^9 :=
  Nat.xor_lt_two_pow (Nat.or_lt_two_pow (H.code hi.le) (H.code hi)) (by decide)

end RankCompetition.NR01.Gale.Sweep
