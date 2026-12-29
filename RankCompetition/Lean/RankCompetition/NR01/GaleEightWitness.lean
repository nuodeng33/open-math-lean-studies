module

public import RankCompetition.NR01.GaleEightMachine

/-! Terminal tests on a prefix of seventeen entries. A witness specifies
two singleton differences on the same label. The two cross distances
are bounded by the two original distances, with one strict improvement. -/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Gale.Small.Run

structure Clue where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  label : ℕ

def distance (i j : ℕ) := (i-(j+1)) + (j-i)

def beats (a b c d : ℕ) : Bool :=
  decide (a ≤ 8 ∧ b ≤ 8 ∧ 0 < b ∧ c < a ∧ d ≤ b)

def hit (i j k l : ℕ) :=
  let a := distance i j
  let b := distance k l
  let c := distance i l
  let d := distance k j
  beats a b c d || beats a b d c

def face (bag w i : ℕ) := (bag >>> (9*read w (16-i))) % 512

def alone (bag w i j a : ℕ) :=
  (face bag w i &&& ((face bag w j ||| face bag w (j+1)) ^^^ 255)) == (1 <<< a)

def witness (bag w : ℕ) (r : Clue) :=
  decide (r.i ≤ 16 ∧ r.j < 16 ∧ r.k ≤ 16 ∧ r.l < 16 ∧ r.label < 8) &&
  hit r.i r.j r.k r.l && alone bag w r.i r.j r.label && alone bag w r.k r.l r.label

def finish (bag : ℕ) (hints : List Clue) (w : ℕ) :=
  hints.any (witness bag w)

end RankCompetition.NR01.Gale.Small.Run
