module

public import RankCompetition.NR01.GaleTenIndex

/-!
# Testing the angle tuples against the gap columns
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

def dist (a b : ℕ) := min ((a+40-b)%40) ((b+40-a)%40)

def seq (a b c e f g : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e
  | 4 => f
  | _ => g

def supports (dirty : Bool) (j a b c e f g : ℕ) : Bool :=
  let u := seq a b c e f g
  decide (j < rows dirty) && (List.range 15).all fun t =>
    ((col t >>> (22*j)) % 4194304) == (1 <<< dist (u (left t)) (u (right t)))

def certify (p q r s : ℕ) :=
  let i := baseRow p q r s
  let h := p != 2
  (supports h i 0 1 p q r s && supports h (i+1) 0 p 1 q s r) &&
  (h || (supports false (i+2) 1 0 p r q s &&
         supports false (i+3) 1 p 0 r s q &&
         supports false (i+4) p 0 1 s q r &&
         supports false (i+5) p 1 0 s r q))

def power (k : ℕ) := 12207 ^ k % 65521

def score (i j k l p q : ℕ) :=
  (power i + power j) * power (k+l) +
  (power k + power l) * power (p+q) +
  (power p + power q) * power (i+j)

def incidence (i j k l p q : ℕ) : Bool :=
  score i j k l p q % 65521 == score i j p q k l % 65521

def sweep (q : ℕ) : Bool :=
  (List.range q).all fun r => (List.range r).all fun s =>
    (List.range s).all fun p =>
      !decide (p = 2 ∨ 4 ≤ p ∧ p ≤ 21) || !incidence 0 q 1 r p s || certify p q r s

end RankCompetition.NR01.Odd.Ten.Forty.Check
