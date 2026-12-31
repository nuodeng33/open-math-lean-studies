import LatticeBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace BitWindows.Binary

abbrev F := ZMod 2
abbrev Vec (J : Type*) := J → F

theorem twoValues : ∀ a : F, a = 0 ∨ a = 1 := by decide
theorem charTwo : ∀ a : F, a+a = 0 := by decide

def read (a : F) : ℤ := if a = 1 then 1 else 0

theorem zeroRead : read 0 = 0 := by decide
theorem oneRead : read 1 = 1 := by decide

theorem readSquare : ∀ a : F, read a * read a = read a := by decide
theorem readSum : ∀ a b : F, read (a+b) = read a + read b - 2 * read a * read b := by decide

variable {J : Type*}

def unit [DecidableEq J] (j : J) : Vec J := fun i => if i = j then 1 else 0

theorem twice (x : Vec J) : x+x = 0 := by
  funext i
  exact charTwo _

theorem sumEqZero {x y : Vec J} : x+y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (twice y).symm)
  · rintro rfl
    exact twice _

variable [Fintype J]

def dot (a x : Vec J) : F := ∑ i, a i * x i

theorem dotLeft (a b x : Vec J) : dot (a+b) x = dot a x + dot b x := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dotRight (a x y : Vec J) : dot a (x+y) = dot a x + dot a y := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def system (J : Type*) [Fintype J] : Bits (Vec J) (Vec J) where
  bit a x := read (dot a x)
  twice := twice
  off x := by simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zeroRead]
  idem a x := readSquare _
  xor a b x := by rw [dotLeft]; exact readSum _ _

theorem caseBit (a x : Vec J) : (system J).bit a x = read (dot a x) := rfl

variable [DecidableEq J]

theorem dotUnit (i : J) (x : Vec J) : dot (unit i) x = x i := by
  simp only [dot,unit,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']

theorem get (i : J) (x : Vec J) : (system J).bit (unit i) x = read (x i) := by
  rw [caseBit,dotUnit]

theorem complete (J : Type*) [Fintype J] [DecidableEq J] :
    (system J).realizes unit := by
  intro t
  refine ⟨fun i => if i ∈ t then 1 else 0,?_⟩
  intro i
  rw [get]
  split
  · exact oneRead
  · exact zeroRead

theorem spanning (x : Vec J) : ∃ t : List J, x = (t.map unit).sum := by
  let s := Finset.univ.filter (fun j => x j = 1)
  refine ⟨s.toList,?_⟩
  rw [← List.sum_toFinset unit s.nodup_toList,Finset.toList_toFinset]
  funext i
  rw [Finset.sum_apply]
  unfold unit
  rw [Finset.sum_ite_eq]
  simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases twoValues (x i) with h | h <;> rw [h] <;> decide

theorem kernel (l : List (Vec J)) (hl : l.length < Fintype.card J) :
    ∃ t : Vec J, t ≠ 0 ∧ ∀ a ∈ l, dot a t = 0 := by
  let φ : Vec J → Fin l.length → F := fun x i => dot (l.get i) x
  have lt : Fintype.card (Fin l.length → F) < Fintype.card (Vec J) := by
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,F,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) hl
  by_contra no
  apply (Nat.not_le.mpr lt)
  apply Fintype.card_le_of_injective φ
  intro x y he
  by_contra hxy
  apply no
  refine ⟨x+y,mt sumEqZero.mp hxy,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  have hi : dot (l.get i) x = dot (l.get i) y := congrFun he i
  rw [dotRight,hi,charTwo]

end BitWindows.Binary
