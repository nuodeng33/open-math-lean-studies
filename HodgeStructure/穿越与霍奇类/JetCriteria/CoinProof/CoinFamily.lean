import CoinRule
namespace CoinFamily
open CoinWord CoinRule

structure Triple where
  zero : Nat
  one : Nat
  pole : Nat

def Triple.word (t : Triple) : List Nat := [t.zero,t.one,t.pole]
def Triple.valid (m : Nat) (t : Triple) : Bool :=
  (t.zero+t.one+t.pole)%m == 0 && Nat.gcd (Nat.gcd t.zero t.one) m == 1

structure Row where
  number : Nat
  point : List Int

def Row.weight (ts : List Triple) (r : Row) : Nat :=
  ((r.point.zip ts).map (fun (u,t) =>
    if u==100 then t.one else if u<0 then u.natAbs*t.pole else u.natAbs*t.zero)).sum

def Row.valid (order : List Nat) (r : Row) : Bool :=
  r.number>0 && r.point.length==4 && r.point.any (fun x => x != 0) &&
  r.point.count 100 ≤ 1 &&
  (List.range 4).all (fun i =>
    r.point[i]?.getD 0 != 100 || (List.range 4).all fun j =>
      j==i || r.point[j]?.getD 0 == 0 || order[i]?.getD 4 < order[j]?.getD 4)

def degree (rs : List Row) (i : Nat) (f : Int → Nat) : Nat :=
  (rs.map (fun r => r.number*f (r.point[i]?.getD 0))).sum

def overOne (u : Int) : Nat := if u==100 then 1 else 0
def overZero (u : Int) : Nat := if u==100 then 0 else u.toNat
def overPole (u : Int) : Nat := (-u).toNat

def counts (rs : List Row) (f : Int → Nat) : List Nat :=
  (List.range 4).map (fun i => degree rs i f)

def gcdTotal (m : Nat) (ts : List Triple) (rs : List Row) : Nat :=
  (rs.map (fun r => r.number*Nat.gcd (r.weight ts) m)).sum

def valid (m : Nat) (ts : List Triple) (rs : List Row)
    (order degrees : List Nat) (g : Nat) : Bool :=
  ts.length==4 && ts.all (Triple.valid m) &&
  order.length==4 && (List.range 4).all (fun i => order.contains i) &&
  rs.all (Row.valid order) &&
  degrees.all (fun x => 0<x) && counts rs overZero == degrees &&
  counts rs overPole == degrees && counts rs overOne == degrees &&
  rs.foldl (fun h r => Nat.gcd h (r.weight ts)) m == 1 &&
  gcdTotal m ts rs == g && m*degrees.sum < g

def word (ts : List Triple) : List Nat := ts.flatMap Triple.word

def package (m : Nat) (p : List Nat) (ts : List Triple) (rs : List Row)
    (order degrees : List Nat) (g : Nat) : Bool :=
  test m p (word ts) && valid m ts rs order degrees g

theorem data {m : Nat} {p : List Nat} {ts : List Triple} {rs : List Row}
    {order degrees : List Nat} {g : Nat} (h : package m p ts rs order degrees g=true) :
    (balanced m (word ts)=true ∧ ¬ Made m (word ts)) ∧
    valid m ts rs order degrees g=true ∧ m*degrees.sum < gcdTotal m ts rs := by
  simp only [package, Bool.and_eq_true] at h
  refine ⟨excluded h.1,h.2,?_⟩
  have e := h.2
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  rw [e.1.2]
  exact e.2

end CoinFamily
