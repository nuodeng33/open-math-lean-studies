import Mathlib.Algebra.Ring.Basic

namespace AbelSurface

abbrev Code := Option (Bool × List ℕ)

def left (k : ℕ) : Code → Code
  | none => none
  | some (b,v) => some (!b,k::v)

def sortIn (i : ℕ) : List ℕ → Code
  | [] => some (false,[i])
  | j::v => if i=j then none else if i<j then some (false,i::j::v)
            else left j (sortIn i v)

def flip : Code → Code
  | none => none
  | some (b,v) => some (!b,v)

def prepend (i : ℕ) : Code → Code
  | none => none
  | some (false,v) => sortIn i v
  | some (true,v) => flip (sortIn i v)

def reduce : List ℕ → Code
  | [] => some (false,[])
  | i::v => prepend i (reduce v)

variable {R : Type*} [Ring R]

structure Law (e : ℕ → R) : Prop where
  repeat_zero : ∀ i, e i * e i = 0
  reverse : ∀ i j, e i * e j = -(e j * e i)

def word (e : ℕ → R) : List ℕ → R
  | [] => 1
  | i::v => e i * word e v

def result (e : ℕ → R) : Code → R
  | none => 0
  | some (false,v) => word e v
  | some (true,v) => -(word e v)

variable (e : ℕ → R)

theorem flip_result (c : Code) : result e (flip c) = - result e c := by
  rcases c with _|⟨_ | _,v⟩ <;> simp [flip,result]

theorem left_result (j : ℕ) (c : Code) :
    result e (left j c) = -(e j * result e c) := by
  rcases c with _|⟨_ | _,v⟩ <;> simp [left,result,word]

theorem sort_result (h : Law e) (i : ℕ) (v : List ℕ) :
    result e (sortIn i v) = e i*word e v := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    rw [sortIn]
    by_cases hi : i=j
    · subst j
      simp [word,result,←mul_assoc,h.repeat_zero]
    rw [ite_eq_right hi]
    split
    · rfl
    · rw [left_result, ih, word, ←mul_assoc, ←mul_assoc, h.reverse j i,neg_mul, neg_neg]

theorem prepend_result (h : Law e) (i : ℕ) (c : Code) :
    result e (prepend i c) = e i * result e c := by
  rcases c with _|⟨_ | _,v⟩
  · exact (mul_zero _).symm
  · exact sort_result e h i v
  · change result e (flip (sortIn i v)) = e i * (-word e v)
    rw [flip_result,sort_result e h, mul_neg]

theorem word_result (h : Law e) (v : List ℕ) :
    word e v = result e (reduce v) := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [word, reduce, prepend_result e h, ih]

end AbelSurface
