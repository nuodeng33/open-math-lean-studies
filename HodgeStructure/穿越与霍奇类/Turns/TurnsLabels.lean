import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace GridTurns

variable {k : ℕ}


abbrev Word (k : ℕ) := Fin k → Bool
abbrev Cut (k : ℕ) := Fin (k+1)

structure Vertex (k : ℕ) where
  row : Word k
  mark : Bool
  tilt : Word k

theorem vertex_eq {v u : Vertex k} (a : v.row = u.row)
    (b : v.mark = u.mark) (c : v.tilt = u.tilt) : v = u := by
  cases v; cases u
  congr

def tags (k : ℕ) : Vertex k ≃ (Word k × Bool × Word k) where
  toFun x := (x.row,x.mark,x.tilt)
  invFun y := ⟨y.1,y.2.1,y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (Vertex k) := Fintype.ofEquiv _ (tags k).symm

theorem tag_count (k : ℕ) : Fintype.card (Vertex k) = 2^(2*k+1) := by
  rw [Fintype.card_congr (tags k)]
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [show 2*k+1=k+(1+k) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_one]

def bit (a : Cut k) (i : Fin k) : Bool := decide (i.val < a.val)
def patch (e r z d w : Bool) : Bool := r ^^ (e && d) ^^ (e && w) ^^ (d && z)

def step (x : Vertex k) (a : Cut k) (w : Bool) : Vertex k where
  row i := x.row i ^^ bit a i
  mark := w
  tilt i := patch (x.row i) (x.tilt i) x.mark (x.row i ^^ bit a i) w

theorem step_back (x : Vertex k) (a : Cut k) (w : Bool) :
    step (step x a w) a x.mark = x := by
  have hb : ∀ e b : Bool, (e ^^ b ^^ b) = e := by decide
  have hr : ∀ e r z b w : Bool,
      patch (e ^^ b) (patch e r z (e ^^ b) w) w (e ^^ b ^^ b) z = r := by decide
  apply vertex_eq
  · exact funext fun i => hb (x.row i) (bit a i)
  · rfl
  · exact funext fun i => hr (x.row i) (x.tilt i) x.mark (bit a i) w

theorem prefix_inj {a b : Cut k} (h : bit a = bit b) : a = b := by
  apply Fin.ext
  by_contra hn
  have t : min a.val b.val < k := by omega
  have e := congrFun h ⟨_,t⟩
  simp [bit] at e
  omega

theorem step_inj (x : Vertex k) {a b : Cut k} {w v : Bool}
    (h : step x a w = step x b v) : a = b ∧ w = v := by
  have hb : ∀ x a b : Bool, (x ^^ a) = (x ^^ b) → a = b := by decide
  refine ⟨prefix_inj ?_,congrArg Vertex.mark h⟩
  exact funext fun i => hb (x.row i) _ _ (congrArg (fun p => p.row i) h)

def Adjacent (x y : Vertex k) : Prop :=
  ∃ a : Cut k, y.row = (fun i => x.row i ^^ bit a i) ∧
     ∀ i, y.tilt i = patch (x.row i) (x.tilt i) x.mark (y.row i) y.mark

theorem adjacent_iff (x y : Vertex k) :
    Adjacent x y ↔ ∃ a : Cut k, y = step x a y.mark := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a,vertex_eq h rfl (funext fun i => by rw [g i,h];rfl)⟩
  · rintro ⟨a,h⟩
    exact ⟨a,congrArg Vertex.row h,fun i => by
      rw [congrArg Vertex.row h,congrArg Vertex.tilt h]; rfl⟩

theorem adjacent_symm {x y : Vertex k} (h : Adjacent x y) : Adjacent y x := by
  obtain ⟨a,g⟩ := (adjacent_iff x y).mp h
  apply (adjacent_iff y x).mpr
  exact ⟨a,by rw [g,step_back]⟩

end GridTurns
