import RulingBranches
import Mathlib.Basic.Real.Basic

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I]
  {E : I → I → ℤˣ → Prop}

abbrev Lifted (I : Type*) := I → I × ℤˣ

def tag (s : ℤˣ) (p : I × ℤˣ) : I × ℤˣ := (p.1,s*p.2)

def move (i j : I) (s : ℤˣ) (x : Lifted I) (k : I) :=
  if k=i then tag s (x j) else if k=j then tag s (x i) else x k

inductive Travel (E : I → I → ℤˣ → Prop) : Lifted I → Lifted I → Prop
| stay (x : Lifted I) : Travel E x x
| go (x : Lifted I) {i j : I} {s : ℤˣ} (h : E i j s) : Travel E x (move i j s x)
| comp {x y z} (h : Travel E x y) (k : Travel E y z) : Travel E x z

def Available (E : I → I → ℤˣ → Prop) (i j : I) (s : ℤˣ) :=
  ∀ x, Travel E x (move i j s x)

omit [DecidableEq I] in
theorem tag_square (s : ℤˣ) (p : I × ℤˣ) : tag s (tag s p) = p := by
  simp [tag,← mul_assoc,Int.units_mul_self]

theorem move_reverse (i j : I) (s : ℤˣ) (x : Lifted I) :
    move j i s x = move i j s x := by
  funext k
  by_cases hi : k = i
  · subst k
    by_cases h : i = j <;> simp [move,h]
  · by_cases hj : k = j
    · subst k; simp [move,hi]
    · simp [move,hi,hj]

theorem move_triangle {i j k : I} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    (s t : ℤˣ) (x : Lifted I) :
    move i j s (move j k t (move i j s x)) = move i k (s*t) x := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [move,tag,hj.symm,hk.symm,mul_assoc]
  by_cases hb : a = j
  · subst a
    simp [move,hi,hj,hk,hi.symm,tag_square]
  by_cases hc : a = k
  · subst a
    simp [move,tag,hi.symm,hj.symm,hk.symm,mul_comm,mul_left_comm]
  simp [move,ha,hb,hc]

theorem reverse {i j : I} {s : ℤˣ} (h : Available E i j s) : Available E j i s :=
  fun x => by rw [move_reverse]; exact h x

theorem triangle {i j k : I} {s t : ℤˣ} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    (hs : Available E i j s) (ht : Available E j k t) :
    Available E i k (s*t) := by
  intro x
  rw [← move_triangle hi hj hk s t]
  exact Travel.comp (hs x) (Travel.comp (ht _) (hs _))

end
end RulingTrace
