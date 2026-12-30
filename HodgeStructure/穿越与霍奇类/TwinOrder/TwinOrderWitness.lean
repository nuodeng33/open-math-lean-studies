import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace TwinOrder

inductive Group
  | a
  | b
deriving DecidableEq, Repr

def p : Group → ℕ
 | .a => 17
 | .b => 19

def tangents : Group → List ℕ
 | .a => [6,7,8,9]
 | .b => [5,6,7,8]

def start : Group → ℕ
 | .a => 2
 | .b => 3

def place (g : Group) (j r : ℕ) : Prop :=
  r ∈ tangents g ∧ 0 < (j*r)%p g ∧ 0 < (j*(p g+1-r))%p g ∧
  (j*r)%p g + (j*(p g+1-r))%p g = j

instance (g : Group) (j r : ℕ) : Decidable (place g j r) := by
  unfold place
  infer_instance

theorem grid (g : Group) :
    ∀ j ∈ List.range (p g), start g ≤ j →
      ∃ r ∈ tangents g, place g j r := by
  cases g <;> decide

theorem hit {g : Group} {j : ℕ} (hj : j < p g) (h : start g ≤ j) :
    ∃ r, place g j r := by
  obtain ⟨r,_,q⟩ := grid g j (List.mem_range.mpr hj) h
  exact ⟨r,q⟩

def fixed (g : Group) (j : ℕ) := if start g ≤ j then p g-1-j else 0

def extendsAt (g : Group) (j m k : ℕ) : Prop :=
   ∀ r, place g j r →
     m*p g ≤ k+m*(1+(j*r)%p g+(j*(p g+1-r))%p g)

theorem count {g : Group} {j m k : ℕ} (h : j < p g)
    (e : extendsAt g j m k) :
    m*fixed g j ≤ k := by
  unfold fixed
  split
  next l =>
    obtain ⟨r,b⟩ := hit h l
    have x := e r b
    have w := b.2.2.2
    have z : 1+(j*r)%p g+(j*(p g+1-r))%p g=1+j := by omega
    rw [z] at x
    rw [Nat.sub_sub,Nat.mul_sub]
    omega
  next => simp

end TwinOrder
