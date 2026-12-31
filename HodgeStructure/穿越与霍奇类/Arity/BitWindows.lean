import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace BitWindows

variable {W X Y : Type*} [AddCommGroup W] [AddCommGroup Y]

structure Bits (W X : Type*) [AddCommGroup W] where
  bit : W → X → ℤ
  twice : ∀ a : W, a+a = 0
  off : ∀ x, bit 0 x = 0
  idem : ∀ a x, bit a x * bit a x = bit a x
  xor : ∀ a b x, bit (a+b) x = bit a x + bit b x - 2 * bit a x * bit b x

namespace Bits

variable (B : Bits W X)

def mon (l : List W) (x : X) : ℤ := (l.map (fun a => B.bit a x)).prod

theorem cons (a : W) (l : List W) (x : X) :
    B.mon (a::l) x = B.bit a x * B.mon l x := by
  simp only [mon, List.map_cons, List.prod_cons]

theorem constantOff (l : List W) : B.mon (0::l) = 0 := by
  funext x
  rw [cons, B.off, zero_mul]
  rfl

theorem square (a : W) (l : List W) : B.mon (a::a::l) = B.mon (a::l) := by
  funext x
  rw [cons,cons,← mul_assoc,B.idem]

theorem identity (a b : W) (l : List W) :
    B.mon (a::l) + B.mon (b::l) - B.mon ((a+b)::l) =
      B.mon (a::b::l) + B.mon (a::b::l) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, cons, B.xor]
  ring

theorem rearrange {l m : List W} (h : l.Perm m) : B.mon l = B.mon m := by
  funext x
  exact (h.map (fun a => B.bit a x)).prod_eq

def depends (l : List W) (f : X → ℤ) : Prop :=
  ∀ x y, (∀ a ∈ l, B.bit a x = B.bit a y) → f x = f y

theorem subsetMon {l m : List W} (h : l ⊆ m) : B.depends m (B.mon l) := by
  intro x y eq
  unfold mon
  rw [List.map_congr_left (fun a ha => eq a (h ha))]

theorem sumMon {a b : W} {l m : List W} (h : a::b::l ⊆ m) :
    B.depends m (B.mon ((a+b)::l)) := by
  intro x y eq
  have ha := eq a (h (by simp))
  have hb := eq b (h (by simp))
  have ht : l ⊆ m := fun _ hl => h (by simp [hl])
  rw [cons,cons,B.xor,B.xor,ha,hb,B.subsetMon ht x y eq]

def Window (v : (X → ℤ) → Y) (k : ℕ) (A : List W) (f : (X → ℤ) →+ Y) : Prop :=
  ∀ l : List W, l.length ≤ k → B.depends A (B.mon l) → v (B.mon l) = f (B.mon l)

def Coherent (v : (X → ℤ) → Y) (k : ℕ) : Prop :=
  ∀ A : List W, A.length ≤ k+1 → ∃ f : (X → ℤ) →+ Y, B.Window v k A f

variable (k : ℕ) (v : (X → ℤ) → Y)

def extend (l : List W) : Y :=
  if l.length ≤ k then v (B.mon l) else
    match l with
    | a::b::t => extend (a::t) + extend (b::t) - extend ((a+b)::t)
    | _ => 0
termination_by l.length
decreasing_by all_goals simp

theorem short {l : List W} (ht : l.length ≤ k) :
    B.extend k v l = v (B.mon l) := by
  unfold extend
  exact ite_eq_left ht

theorem long {t : List W} (a b : W) (ht : k < t.length+2) :
    B.extend k v (a::b::t) =
      B.extend k v (a::t) + B.extend k v (b::t) - B.extend k v ((a+b)::t) := by
  rw [extend,ite_eq_right (by simp only [List.length_cons]; omega)]

variable {B k v}

theorem step {A l : List W} {f : (X → ℤ) →+ Y} (hk : 1 ≤ k)
    (hf : B.Window v k A f) (hlen : l.length = k+1) (hsub : l ⊆ A) :
    B.extend k v l = f (B.mon l + B.mon l) := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen; omega
  | a::b::t =>
    simp only [List.length_cons] at hlen
    have hi : a::t ⊆ A := fun _ h => hsub (by simp at h ⊢; tauto)
    have hj : b::t ⊆ A := fun _ h => hsub (by simp at h ⊢; tauto)
    have ht : t.length + 1 ≤ k := by omega
    rw [B.long k v a b (by omega), B.short k v (l := a::t) ht,
      B.short k v (l := b::t) ht, B.short k v (l := (a+b)::t) ht,
      hf (a::t) ht (B.subsetMon hi), hf (b::t) ht (B.subsetMon hj),
      hf ((a+b)::t) ht (B.sumMon hsub),
      ← B.identity, map_sub, map_add]

end Bits

end BitWindows
