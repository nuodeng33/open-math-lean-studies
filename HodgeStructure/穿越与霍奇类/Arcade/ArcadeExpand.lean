import ArcadeWords
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace AbelSurface

abbrev Words := List (List ℕ)
def times (a b : Words) : Words := a.flatMap fun v => b.map (fun w => v ++ w)
def letters (a : List ℕ) : Words := a.map fun i => [i]

def keep (l : List Code) : List Code := l.filter Option.isSome
def clean (a : Words) : List Code := keep (a.map reduce)

variable {R : Type*} [Ring R] (e : ℕ → R)

def expand (a : Words) : R := (a.map (word e)).sum
def printed (l : List Code) : R := (l.map (result e)).sum

theorem word_product (v w : List ℕ) :
    word e (v ++ w) = word e v * word e w := by
  induction v with
  | nil => simp [word]
  | cons i v ih => simp [word,ih,mul_assoc]

theorem row (v : List ℕ) (w : Words) :
    expand e (w.map fun r => v ++ r) = word e v * expand e w := by
  induction w with
  | nil => simp [expand]
  | cons i w ih =>
    unfold expand at *
    simp only [List.map_cons,List.sum_cons, word_product, mul_add,ih]

theorem expand_append (a b : Words) :
    expand e (a++b) = expand e a + expand e b := by
  simp [expand]

theorem expand_times (a b : Words) :
    expand e (times a b) = expand e a * expand e b := by
  induction a with
  | nil => simp [times,expand]
  | cons i a ih =>
    unfold times at *
    rw [List.flatMap_cons,expand_append,row,ih]
    simp [expand,add_mul]

theorem keep_print (l : List Code) :
    printed e (keep l) = printed e l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp [printed,keep,result] at ih ⊢ <;> exact ih

theorem evaluate (h : Law e) (a : Words) :
    expand e a = printed e (clean a) := by
  rw [clean,keep_print,printed,expand,List.map_map]
  congr 2
  exact funext (word_result e h)

end AbelSurface
