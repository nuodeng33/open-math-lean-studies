module

public import RankCompetition.NR01.GaleEightBase
public import RankCompetition.NR01.GaleClassCount
public import RankCompetition.NR01.GaleClassCovering

/-! The possible spokes encoded by a sign word and a word of strict increases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Classify

def decode (m u : ℕ) : Face m := univ.filter fun i => u.testBit i.val
def ink (m : ℕ) (z : Roster) (i : Label m) := z.sign.testBit i.val

def allowed (m : ℕ) :=
  collect (fun k => if raw k < bit m then bit (10*k) else 0) 120

def mask (m s t : ℕ) := choices s t &&& allowed m

def route (m d i : ℕ) := if d < m then (d+i)%m else (d-i)%m

def wrapped (m d i : ℕ) :=
  if d < m then decide (m ≤ d+i) else decide (d-i < m)

def phase (m s c d i : ℕ) :=
  Bool.xor (Bool.xor (s.testBit (route m d i)) (c.testBit i)) (wrapped m d i)

def agree (m s c d : ℕ) :=
  allBelow (fun i => phase m s c d i == phase m s c d 0) m

def shifted (m d x : ℕ) :=
  collect (fun i => if x.testBit i then bit (route m d i) else 0) m

def includes (m d : ℕ) (z : Roster) :=
  collect (fun k => includeFace (shifted m d (z.entry k))) z.size

def fits (m cutoff count : ℕ) (book : ℕ → Roster) (hint : ℕ → ℕ → ℕ) (s t : ℕ) :=
  let x := mask m s t
  let w := hint s t
  let j := w/32
  let d := w%32
  let z := book j
  decide (x%1023 < cutoff) ||
    (decide (j < count) && decide (d < 2*m) && agree m s z.sign d &&
      ((x &&& includes m d z) == x))

def sweep (m cutoff count : ℕ) (book : ℕ → Roster) (hint : ℕ → ℕ → ℕ) (a k : ℕ) :=
  allBelow (fun i => allBelow (fits m cutoff count book hint (a+i)) (2^(m-1))) k

def Complete (m cutoff count : ℕ) (book : ℕ → Roster) (hint : ℕ → ℕ → ℕ) :=
  ∀ s < 2^(m-1), ∀ t < 2^(m-1), fits m cutoff count book hint s t = true

theorem sweep_at {m cutoff count a k s t : ℕ} {book : ℕ → Roster} {hint : ℕ → ℕ → ℕ}
    (h : sweep m cutoff count book hint a k = true)
    (h₀ : a ≤ s) (h₁ : s < a+k) (ht : t < 2^(m-1)) :
    fits m cutoff count book hint s t = true := by
  have he := allBelow_sound h (show s-a < k by omega)
  simpa only [Nat.add_sub_of_le h₀] using allBelow_sound he ht

structure Pattern {n m : ℕ} [NeZero n] (z : Roster) (f : Fin n → Face m) : Prop where
  eligible : ∀ i, ∃ j < z.size, f i = decode m (z.entry j)
  inj : Function.Injective f
  outside : ∀ (i k : Fin n), k ≠ i → k ≠ i+1 → ¬ f k ⊆ change f i
  separation : ∀ X Y, Cut (ink m z) X Y → Avoids f X Y ∧ Avoids f Y X
  singleton : ∀ (i j k l : Fin n) (a : Label m),
    f i \ change f j = {a} → f k \ change f l = {a} →
    slack n i (j+1) * slack n k (l+1) ≤ slack n i (l+1) * slack n k (j+1)

def Occurs (n m : ℕ) [NeZero n] (z : Roster) :=
  ∀ key : Face m → ℕ, ∃ f : Fin n → Face m,
    Pattern z f ∧ ∀ i, key (f 0) ≤ key (f i)

end RankCompetition.NR01.Gale.Small
