import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]

def index (i : C) : ℕ := (Fintype.equivFin C i).val

def position (i : C) : ℕ := index i + (2*Fintype.card C)*(index i)^2

theorem index_lt (i : C) : index i < Fintype.card C := (Fintype.equivFin C i).isLt

theorem index_inj : Function.Injective (index (C:=C)) :=
  fun _ _ e => (Fintype.equivFin C).injective (Fin.ext e)

theorem boundedPart {p q h : ℤ} (hp : |p| < h) (he : p+h*q = 0) : p=0 ∧ q=0 := by
  have hh : 0 < h := lt_of_le_of_lt (abs_nonneg _) hp
  have hu := abs_lt.mp hp
  rcases lt_trichotomy q 0 with hq|hq|hq
  · have hq' : q ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left hq' hh.le]
  · rw [hq,mul_zero,add_zero] at he
    exact ⟨he,hq⟩
  · have hq' : 1 ≤ q := hq
    nlinarith [mul_le_mul_of_nonneg_left hq' hh.le]

theorem separated {x y z w : C}
    (h : position x + position w = position z + position y) :
    (x = y ∧ z = w) ∨ (x=z ∧ y=w) := by
  let a := (index x:ℤ)
  let b := (index y:ℤ)
  let c := (index z:ℤ)
  let d := (index w:ℤ)
  let M := (Fintype.card C : ℤ)
  have hx := index_lt x
  have hy := index_lt y
  have hz := index_lt z
  have hw := index_lt w
  have he := congrArg (Nat.cast (R:=ℤ)) h
  simp only [position,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  have hh : |a+d-c-b| < 2*M := by
    rw [abs_lt]
    unfold a b c d M
    omega
  obtain ⟨h0,h1⟩ := boundedPart (q:=a^2+d^2-c^2-b^2) hh
    (by unfold a b c d M; linarith)
  have h2 : (a-b)*(a-c) = 0 := by
    have he' : d = c+b-a := by linarith
    rw [he'] at h1
    linarith
  rcases mul_eq_zero.mp h2 with h2|h2
  · left
    constructor <;> apply index_inj <;> unfold a b c d at * <;> omega
  · right
    constructor <;> apply index_inj <;> unfold a b c d at * <;> omega

end
end ParallelTrace
