module

public import RankCompetition.TR05.JetTriangleBand
public import RankCompetition.TR05.JetTwinTree

/-!
Verify the small leading axes by descending through the other dimensions. Each branch stops when the square bound holds.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle.Lift

variable {a b c j l w u t r q k z : ℕ}
def marked (a b c t : ℕ) : Bool :=
  (a==4 && b==6 && c==4 && t==7) ||
  (a==5 && b==8 && c==5 && t==11) ||
  (a==6 && b==7 && c==4 && t==10) ||
  (a==6 && b==8 && c==5 && t==12) ||
  (a==6 && b==8 && c==6 && t==15) ||
  (a==7 && b==9 && c==4 && t==12) ||
  (a==7 && b==12 && c==6 && t==18)

def localFit (a b c k t : ℕ) : Bool :=
  (k==1 && marked a b c t) || (k==c && Twin.Check.plain a b c t) ||
  (k==a && Twin.Check.plain c b a t) || (k==b && Twin.Check.plain c a b t) ||
  (k==2*c && smallCase a b c t)

def budget (a b c : ℕ) := if a ≤ c+4 then 2*b else 2*c

open Twin.Test

def base (a b c k t : ℕ) :=
  (decide (2≤t) && decide (t ≤ Triangle.top a b c) &&
   (a != 8 || b != 9 || c != 8) && k==budget a b c) || localFit a b c k t

def run (a b c k : ℕ) : List ℕ → ℕ → Bool
  | [], t => base a b c k t
  | j::l,t =>
    decide (2 ≤ t/j) &&
    decide (upper t j*(height l+(a+b+c-3)-1)+t+prod l*k ≤ prod l*(a*b*c)) &&
    run a b c k l (upper t j)

def useAxis (a b c j t k : ℕ) : Bool :=
  decide (2 ≤ t/j) &&
    decide (upper t j*(a+b+c-3-1)+t+k ≤ a*b*c) &&
    localFit a b c k (upper t j)

def swap (a b c j t : ℕ) :=
  useAxis a b j c t 1 || useAxis a b j c t j || useAxis c b j a t j

def mass (a b c : ℕ) (l : List ℕ) := prod l*(a*b*c)
def width (a b c : ℕ) (l : List ℕ) := a+b+c-2+height l
def cap (a b c : ℕ) (l : List ℕ) := mass a b c l/width a b c l

def past (a b c : ℕ) (l : List ℕ) : Bool :=
  decide (width a b c l ^ 2 * b ≤ mass a b c l)

def turnTest (a b c : ℕ) (l : List ℕ) (t : ℕ) :=
  match l with
  | [j] => swap a b c j t
  | _ => false

def last (a b c : ℕ) (l : List ℕ) : Bool :=
  let t := cap a b c l
  l.isEmpty || decide ((t+upper t b*(a+c-2+height l-1))*b ≤ mass a b c l) ||
    run a b c (budget a b c) l t || run a b c c l t || run a b c a l t ||
    run a b c b l t || run a b c (2*c) l t || run a b c 1 l t || turnTest a b c l t

def visit (a b c : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => past a b c l
  | d+1, m, l => past a b c l || (last a b c l &&
      Twin.Check.each (fun i => visit a b c d (i+2) ((i+2)::l)) (m-1))

def margin (a b c w z : ℕ) : Bool :=
  let P := a+b+c-2+z
  decide (P*(P+w*budget a b c) ≤ w*(a*b*c))

def easy (a b c : ℕ) : Bool :=
  (decide (13≤c) || (decide (2*c≤a) && decide (100≤c*a))) &&
    Twin.Check.each (fun i => margin a b c (i+1) (min a ((i+1)*(c-1)))) 5 &&
    margin a b c 6 a

def panel (a : ℕ) : Bool :=
  Twin.Check.each (fun i =>
    let c := i+3
    Twin.Check.each (fun j =>
      let b := a+1+j
      decide (24*b ≤ a*c) || easy a b c || visit a b c 10 c []) (c-2)) (min a 47-2)

def covers (lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a<hi → ∀ b c, 3≤c → c≤a → c≤47 → a<b → b+2≤a+c →
    a*c < 24*b → easy a b c = true ∨ visit a b c 10 c [] = true

theorem segment {lo n : ℕ} (h : Twin.Check.each (fun i => panel (lo+i)) n = true) :
    covers lo (lo+n) := by
  intro a hl ha b c hc he hu hb hw hv
  have hx := Twin.Check.all h (a-lo) (by omega)
  rw [Nat.add_sub_of_le hl] at hx
  have hy := Twin.Check.all (show Twin.Check.each _ _ = true from hx) (c-3) (by omega)
  rw [Nat.sub_add_cancel hc] at hy
  have hz := Twin.Check.all hy (b-(a+1)) (by omega)
  rw [Nat.add_sub_of_le hb,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hz
  exact (or_assoc.mp hz).resolve_left (by omega)

theorem join {m n k : ℕ} (h : covers m n) (g : covers n k) : covers m k :=
  fun a ha hb => (lt_or_ge a n).elim (h a ha) (fun hh => g a hh hb)

end RankCompetition.TR05.Jet.Triangle.Lift
