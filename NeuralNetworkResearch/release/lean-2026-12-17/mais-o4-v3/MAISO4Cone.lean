import MAISO4Witness
import MAISO4Gain
/-! # Simplicial cones and exact activation decisions -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def V.eval (v : V) (x y z w : ℝ) := v.a*x + v.b*y + v.c*z + v.d*w
def V.tag (v : V) : Tag :=
  ⟨v.a + v.b*B + v.c*B^21 + v.d*B^441, v.a + v.b + v.c + v.d⟩

def V.add (u v : V) : V := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def V.sub (u v : V) : V := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩

def V.le (u v : V) : Bool := u.a ≤ v.a && u.b ≤ v.b && u.c ≤ v.c && u.d ≤ v.d
def V.ok (u v : V) := u.le v || v.le u

theorem V.repr (v : V) : Rep x y z w 1 v.tag (v.eval x y z w) := by
  let a := atom (x:=x) (y:=y) (z:=z) (w:=w)
  have h : Rep x y z w 1 (Tag.plus (Tag.plus (Tag.plus
      ⟨v.a*B^0,v.a⟩ ⟨v.b*B^1,v.b⟩) ⟨v.c*B^21,v.c⟩) ⟨v.d*B^441,v.d⟩)
      (v.a * Ex.val ⟨1,0,0,0⟩ x y z w + v.b * Ex.val ⟨0,1,0,0⟩ x y z w +
       v.c * Ex.val ⟨0,0,1,0⟩ x y z w + v.d * Ex.val ⟨0,0,0,1⟩ x y z w) :=
    (((a ⟨1,0,0,0⟩ v.a).plus (a ⟨0,1,0,0⟩ v.b)).plus (a ⟨0,0,1,0⟩ v.c)).plus (a ⟨0,0,0,1⟩ v.d)
  simpa only [Ex.val,Tag.plus,pow_zero,pow_one,mul_one,one_mul,eval,tag] using h

theorem V.nn (v : V) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ v.eval x y z w := by unfold eval; positivity

theorem V.eval_add (u v : V) : (u.add v).eval x y z w = u.eval x y z w + v.eval x y z w := by
  simp only [eval,add,Nat.cast_add]; ring

theorem V.le_eval {u v : V} (h : u.le v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    u.eval x y z w ≤ v.eval x y z w := by
  simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  unfold eval
  gcongr

theorem V.relu {u v : V} (h : u.ok v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    Rep x y z w 1 (u.sub v).tag (MAIS.relu (u.eval x y z w - v.eval x y z w)) := by
  suffices (u.sub v).eval x y z w = MAIS.relu (u.eval x y z w - v.eval x y z w) by
    rw [←this]; exact V.repr _
  rcases Bool.or_eq_true_iff.mp h with he|he
  · rw [MAIS.relu,max_eq_left (sub_nonpos.mpr (le_eval he hx hy hz hw))]
    simp only [le,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
    simp [eval,sub,Nat.sub_eq_zero_of_le h₁,Nat.sub_eq_zero_of_le h₂,
      Nat.sub_eq_zero_of_le h₃,Nat.sub_eq_zero_of_le h₄]
  · rw [MAIS.relu,max_eq_right (sub_nonneg.mpr (le_eval he hx hy hz hw))]
    simp only [le,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
    simp only [eval,sub,Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄]
    ring

structure Cone where
  a : V
  b : V
  c : V
  t : V

def Cone.Positive (m : Cone) :=
  ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
    0 ≤ F (m.a.eval x y z w) (m.b.eval x y z w) (m.c.eval x y z w) (m.t.eval x y z w)

end Pack

end
end MAIS.O4.Dense
