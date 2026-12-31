import PolarPencil
import Mathlib.Tactic.FieldSimp

namespace QuarticContact

variable {K : Type*} [Field K]

def s5 (f : Fin 5 → K) := f 0 + f 1 + f 2 + f 3 + f 4

def term (r : Bool) (i j : ℕ) (x y : Fin 5) : ℤ :=
  let d := if r then dx else dy
  val i x.val y.val * d j x.val y.val - val j x.val y.val * d i x.val y.val

def ratWeight (K : Type*) [Field K] (r : Bool) (x y : Fin 5) : K :=
  ((conic x.val y.val : K)/2) *
    (((prim x.val : K) + (prim y.val : K) + 204)/12) /
    (denominator r x.val y.val : K)

def ratEntry (K : Type*) [Field K] (r : Bool) (i j : ℕ) : K :=
  s5 fun x => s5 fun y => ratWeight K r x y * (term r i j x y : K)

theorem s5map (f : ℤ → ℤ) (g : Fin 5 → K) (c : K)
    (h : ∀ x : Fin 5, (f x.val : K) = c * g x) :
    (sum5 f : K) = c * s5 g := by
  simp only [sum5,s5,Int.cast_add,mul_add,← h]
  rfl

variable [CharZero K]

theorem exactWeight (r : Bool) (x y : Fin 5) :
    (weight r x.val y.val : K) = 69672960 * ratWeight K r x y := by
  obtain ⟨hw,hd⟩ := grid x y r
  have hn : (denominator r x.val y.val : K) ≠ 0 := by exact_mod_cast hd
  have h := congrArg (Int.cast (R:=K)) hw
  push_cast at h
  unfold ratWeight
  field_simp
  linear_combination 24*h

theorem exactEntry (r : Bool) (i j : ℕ) :
    (entry r i j : K) = 69672960 * ratEntry K r i j := by
  unfold entry ratEntry
  apply s5map
  intro x
  apply s5map
  intro y
  rw [Int.cast_mul,exactWeight,mul_assoc]
  rfl

def read (a b : K) (i j : ℕ) :=
  ratEntry K true i j * a + ratEntry K false i j * b

theorem read_back (a b : K) (i j : ℕ) :
    read a b i j = frm (a/69672960) (b/69672960) i j := by
  unfold read frm
  rw [exactEntry,exactEntry]
  field_simp

theorem matrix (a b : K) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ k : Fin 5, ∀ x y : Fin 5 → K,
      radical (read a b 0 1) (read a b 0 2) (read a b 0 3) (read a b 0 4) (read a b 1 2) (read a b 1 3) (read a b 1 4) (read a b 2 3) (read a b 2 4) (read a b 3 4) x →
      radical (read a b 0 1) (read a b 0 2) (read a b 0 3) (read a b 0 4) (read a b 1 2) (read a b 1 3) (read a b 1 4) (read a b 2 3) (read a b 2 4) (read a b 3 4) y →
      x k = y k → x = y := by
  simp only [read_back]
  have h : (69672960 : K) ≠ 0 := by norm_num
  exact polar _ _ (hn.imp (fun ha => div_ne_zero ha h) (fun hb => div_ne_zero hb h))

end QuarticContact
