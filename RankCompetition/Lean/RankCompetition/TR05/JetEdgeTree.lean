module

public import RankCompetition.TR05.JetTriangleLiftTree
public import RankCompetition.TR05.JetMaxShort

/-!
Eliminate all remaining ordered lists using a dimension estimate or a finite row calculation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Twin.Test (height prod upper)
open Triangle.Lift (width mass cap)

def exceptional (a b c s : ℕ) : Bool :=
  (a==3 && b==6 && c==8 && s==9) ||
    (a==3 && b==8 && c==10 && s==12) ||
    (a==3 && b==10 && c==12 && s==15)

def descend (a b c k : ℕ) : List ℕ → ℕ → Bool
  | [], s => (k==a && decide (4≤b) && decide (2≤s) && decide (s≤a*b/2)) ||
    (k==1 && exceptional a b c s)
  | j::l, s =>
    decide (2 ≤ s/j) &&
    decide (upper s j*(height l+(a+b+c-3)-1)+s+prod l*k ≤ prod l*(a*b*c)) &&
    descend a b c k l (upper s j)

def pair (a b c s : ℕ) :=
  decide (MaxAxis.Ready a b c s (upper s (c/2)))

def paired (a b c : ℕ) (l : List ℕ) (s : ℕ) :=
  match l with
  | [j] =>
    let v := upper s j
    decide (s+v*((a+b+c-3)-1)+1 ≤ a*b*c) &&
      (pair a b c v || pair b c a v || pair a c b v)
  | _ => false

def one (a b : ℕ) (l : List ℕ) (c : ℕ) :=
  let s := cap a b c l
  decide ((s+upper s c*(a+b-2+height l-1))*c ≤ mass a b c l) ||
    descend a b c a l s || paired a b c l s || descend a b c 1 l s

def tall (a b : ℕ) (l : List ℕ) :=
  decide (4*(a+b-2+height l)^2 ≤ prod l*(a*b))

def coarse (a b : ℕ) (l : List ℕ) :=
  let x := a+b-1
  let P := a+b+x-2+height l
  decide (4≤b) && (decide (a*b%2=0) || decide (2*(a+b-2+height l) ≤ a*b)) &&
    decide (P*(P+l.length*a) ≤ l.length*(a*b*x))

def line (a b : ℕ) (l : List ℕ) :=
  coarse a b l ||
    Twin.Check.each (fun i => one a b l (a+b-1+i)) (height l-1)

def visit (a b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => tall a b l
  | e+1, m, l => tall a b l || (line a b l &&
      Twin.Check.each (fun i => visit a b e (i+2) ((i+2)::l)) (m-1))

def test (lo n : ℕ) := Twin.Check.each
  (fun i => let b := lo+i; Twin.Check.each (fun j => visit (2+j) b 12 (2+j) []) (min b 31 - 1)) n

def Verified (lo hi : ℕ) :=
  ∀ a b, lo ≤ b → b < hi → 2≤a → a≤b → a≤31 → visit a b 12 a [] = true

theorem tested {lo n : ℕ} (h : test lo n = true) : Verified lo (lo+n) := by
  intro a b hl ht ha hab hu
  have hz := Twin.Check.all h (b-lo) (by omega)
  rw [Nat.add_sub_of_le hl] at hz
  have hx := Twin.Check.all hz (a-2) (by omega)
  rwa [Nat.add_sub_of_le ha] at hx

theorem Verified.join {lo m hi : ℕ} (h : Verified lo m) (g : Verified m hi) : Verified lo hi :=
  fun a b hb ht => (lt_or_ge b m).elim (fun hh => h a b hb hh) (fun hh => g a b hh ht)

end RankCompetition.TR05.Jet.Edge
