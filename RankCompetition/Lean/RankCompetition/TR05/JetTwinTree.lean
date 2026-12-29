module

public import RankCompetition.TR05.JetTwinMenu

/-!
A finite test for arbitrary smaller dimensions. Arithmetic is checked by kernel reduction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Test

def prod : List ℕ → ℕ
  | [] => 1
  | n::l => n * prod l
def height : List ℕ → ℕ
  | [] => 0
  | n::l => n-1 + height l

def upper (r n : ℕ) := r/n + if r%n=0 then 0 else 1

def bound (a b : ℕ) := if b ≤ a+4 then 2*b else 2*a

def base (a b k t : ℕ) :=
  (decide (2 ≤ t) && decide (t ≤ Check.top a b) && (a != 6 || b != 6) && k==bound a b) ||
  (k==a && Check.plain b b a t) ||
  (a==6 && b==12 && t==27 && k==5)

def run (a b k : ℕ) : List ℕ → ℕ → Bool
  | [], t => base a b k t
  | n::l, t =>
    decide (2 ≤ t/n) &&
    decide (upper t n*(height l+(b+b+a-3)-1) + t + prod l * k ≤ prod l*(b*b*a)) &&
    run a b k l (upper t n)

def mass (a b : ℕ) (l : List ℕ) := prod l * (b*b*a)
def width (a b : ℕ) (l : List ℕ) := b+b+a-2+height l
def cap (a b : ℕ) (l : List ℕ) := mass a b l/width a b l

def past (a b : ℕ) (l : List ℕ) : Bool :=
  decide (width a b l ^ 2 * b ≤ mass a b l)

def last (a b : ℕ) (l : List ℕ) : Bool :=
  let r := cap a b l
  l.isEmpty ||
    decide ((r + upper r b * (b+a-2+height l-1))*b ≤ mass a b l) ||
    run a b (bound a b) l r || run a b a l r || run a b 5 l r ||
    (a==6 && b==6 && l==[2])

/-- Branch on the next smaller dimension. A successful square bound
persists when adjoining any further axes and terminates a whole branch. -/
def visit (a b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => past a b l
  | d+1, m, l => past a b l || (last a b l &&
      Check.each (fun i => visit a b d (i+2) ((i+2)::l)) (m-1))

def panel (b : ℕ) : Bool :=
  Check.each (fun i => visit (i+2) b 10 (i+2) []) (min b 23-1)

def good (lo hi : ℕ) : Prop :=
  ∀ b, lo ≤ b → b < hi → ∀ a, 2 ≤ a → a ≤ b → a ≤ 23 → visit a b 10 a [] = true

theorem span {lo n : ℕ} (h : Check.each (fun i => panel (lo+i)) n = true) :
    good lo (lo+n) := by
  intro b hl hb a ha he ht
  have hx := Check.all h (b-lo) (by omega)
  rw [Nat.add_sub_of_le hl] at hx
  have hv := Check.all (show Check.each _ _ = true from hx) (a-2) (by omega)
  rw [Nat.sub_add_cancel ha] at hv
  exact hv

theorem join {l m n : ℕ} (hl : good l m) (hr : good m n) : good l n := by
  intro b h₁ h₂
  exact (lt_or_ge b m).elim (hl b h₁) (fun h => hr b h h₂)

end Test

end RankCompetition.TR05.Jet.Twin
