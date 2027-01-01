import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic
namespace TrioCore

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

def total (v : Row) : ℤ := v.a + v.b + v.c + v.e
def first (v : Row) : ℤ := 2*v.b + 4*v.c + 6*v.e
def last (v : Row) : ℤ := v.b + 4*v.c + 9*v.e
def balance (d : ℤ) (v : Row) : ℤ :=
  v.a * d^2 + v.b * (d+1)^2 + v.c * (d+2)^2 + v.e * (d+3)^2
def relation (d : ℤ) (v : Row) : Prop := balance d v = 0
def rank (d : ℤ) : ℤ := 3*d^2-2
def cost (d : ℤ) (v : Row) : ℤ :=
  rank d * |v.a| + rank (d+1) * |v.b| + rank (d+2) * |v.c| + rank (d+3) * |v.e|
def small (t : ℤ) (v : Row) : Prop :=
  |v.a| ≤ t ∧ |v.b| ≤ t ∧ |v.c| ≤ t ∧ |v.e| ≤ t
def basic (x : ℤ) : Row := ⟨x,-3*x,3*x,-x⟩
def times (z : ℤ) (v : Row) : Row := ⟨z*v.a,z*v.b,z*v.c,z*v.e⟩
def plus (u v : Row) : Row := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.e+v.e⟩

theorem moments (d : ℤ) (v : Row) :
    balance d v = d*(d*total v + first v) + last v := by
  unfold balance total first last
  ring

theorem basicRelation (d x : ℤ) : relation d (basic x) := by
  unfold relation
  rw [moments]
  unfold total first last basic
  dsimp
  ring

theorem bounds (d t : ℤ) (hd : 3 ≤ d) (ht : 0 ≤ t) (ht3 : t ≤ 3) :
    d^2 ≤ rank (d+t) ∧ rank (d+t) ≤ 12*d^2 := by
  unfold rank
  have h1 : d^2 ≤ (d+t)^2 := by nlinarith
  have h2 : (d+t)^2 ≤ (2*d)^2 := by nlinarith
  constructor <;> nlinarith

end TrioCore
