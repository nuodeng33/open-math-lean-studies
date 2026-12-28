module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring

/-! The uncollected product expansion of the original map.
Each atom records the circuit-variable degree and all source occurrences. -/
@[expose] public section
namespace MultiplicationBudget.PencilJac
open Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

structure Atom where
  degree : ℕ
  weight : ℤ
  indices : List (Fin 31)

abbrev Terms := List Atom

def pair (a b : Atom) : Atom :=
  ⟨a.degree + b.degree, a.weight * b.weight, a.indices ++ b.indices⟩

def combine (p q : Terms) : Terms := p.flatMap fun a => q.map (pair a)

def letter (d : ℕ) (i : Fin 31) : Terms := [⟨d,1,[i]⟩]
def top (d : ℕ) : Terms := [⟨d,1,[]⟩]

def cTerms := top 8 ++ letter 6 21 ++ letter 5 13 ++ letter 3 29 ++
  letter 1 14 ++ letter 2 22 ++ letter 4 1 ++ letter 0 0

def dTerms := top 12 ++ letter 10 23 ++ letter 9 15 ++ letter 8 4 ++
  letter 7 29 ++ [⟨7,1,[21,15]⟩] ++ [⟨7,1,[13,23]⟩] ++ [⟨7,-2,[21,13]⟩] ++
  letter 6 24 ++ letter 5 16 ++ letter 3 30 ++ letter 1 17 ++ letter 2 25 ++
  letter 4 3 ++ letter 0 2

def uTerms := letter 1 18 ++ letter 2 26 ++ letter 4 7 ++ letter 0 6
def vTerms := letter 1 19 ++ letter 2 27 ++ letter 4 9 ++ letter 0 8
def rTerms := letter 1 20 ++ letter 2 28 ++ letter 4 12 ++ letter 0 11

def circuit :=
  combine dTerms (combine cTerms (dTerms ++ combine (letter 0 5) cTerms ++ uTerms) ++ vTerms) ++
    combine (letter 0 10) cTerms ++ rTerms

def sourceClass (i : Fin 31) : ℕ :=
  if i.val < 13 then 0 else if i.val < 21 then 1 else if i.val < 29 then 2 else 3

def degreeSum (v : Fin 31 → ℕ) : List (Fin 31) → ℕ
  | [] => 0
  | i::p => v i + degreeSum v p

def byDegree (d : ℕ) (p : Terms) : Terms :=
  p.filter fun a => Nat.beq a.degree d

def byClass (v : Fin 31 → ℕ) (d : ℕ) (p : Terms) : Terms :=
  p.filter fun a => Nat.beq (degreeSum v a.indices) d

def initialF (d : ℕ) := byDegree d circuit
def initialG (d : ℕ) := byClass (fun i => sourceClass i % 2) (d % 2) (initialF d)
def initialH (d : ℕ) := byClass (fun i => (sourceClass i / 2) % 2) ((d / 2) % 2) (initialG d)

variable {R : Type*} [CommRing R]

def word (x : Fin 31 → R) : List (Fin 31) → R
  | [] => 1
  | i::p => x i * word x p

def value (x : Fin 31 → R) : Terms → R
  | [] => 0
  | a::p => a.weight * word x a.indices + value x p

def shape (x : Fin 31 → R) : Terms → R[X]
  | [] => 0
  | a::p => C (a.weight * word x a.indices) * X^a.degree + shape x p

theorem word_append (x : Fin 31 → R) (q : List (Fin 31)) :
    ∀ p, word x (p ++ q) = word x p * word x q
  | [] => by simp [word]
  | i::p => by rw [List.cons_append,word,word,word_append x q p,mul_assoc]

theorem shape_append (x : Fin 31 → R) (p q : Terms) :
    shape x (p ++ q) = shape x p + shape x q := by
  induction p with
  | nil => simp [shape]
  | cons a p ih => rw [List.cons_append,shape,shape,ih,add_assoc]

theorem shape_pair (x : Fin 31 → R) (a : Atom) (q : Terms) :
    shape x (q.map (pair a)) = C (a.weight * word x a.indices) * X^a.degree * shape x q := by
  induction q with
  | nil => simp [shape]
  | cons b q ih =>
    rw [List.map_cons,shape,ih,shape]
    simp only [pair,Int.cast_mul,word_append,map_mul,pow_add]
    ring

theorem shape_combine (x : Fin 31 → R) (p q : Terms) :
    shape x (combine p q) = shape x p * shape x q := by
  induction p with
  | nil => simp [combine,shape]
  | cons a p ih =>
    rw [combine,List.flatMap_cons,shape_append,shape_pair,shape,add_mul,←ih]
    rfl

theorem shape_letter (x : Fin 31 → R) (d : ℕ) (i : Fin 31) :
    shape x (letter d i) = C (x i) * X^d := by simp [letter,shape,word]

theorem shape_top (x : Fin 31 → R) (d : ℕ) : shape x (top d) = X^d := by
  simp [top,shape,word]

theorem shape_coeff (x : Fin 31 → R) (d : ℕ) (p : Terms) :
    (shape x p).coeff d = value x (byDegree d p) := by
  induction p with
  | nil => simp [shape,byDegree,value]
  | cons a p ih =>
    rw [shape,coeff_add,coeff_C_mul_X_pow,ih]
    simp only [byDegree,List.filter_cons,Nat.beq_eq]
    by_cases ht : d = a.degree
    · rw [ite_eq_left ht,ite_eq_left ht.symm]
      rfl
    · rw [ite_eq_right ht,ite_eq_right (Ne.symm ht),zero_add]

theorem word_scaled (x : Fin 31 → R) (v : Fin 31 → ℕ) (p : List (Fin 31)) :
    word (fun i => C (x i)*X^(v i)) p = C (word x p)*X^(degreeSum v p) := by
  induction p with
  | nil => simp [word,degreeSum]
  | cons i p ih =>
    rw [word,ih,word,degreeSum,map_mul,pow_add]
    ring

theorem value_scaled (x : Fin 31 → R) (v : Fin 31 → ℕ) (d : ℕ) (p : Terms) :
    (value (fun i => C (x i)*X^(v i)) p).coeff d = value x (byClass v d p) := by
  induction p with
  | nil => simp [value,byClass]
  | cons a p ih =>
    rw [value,word_scaled,← mul_assoc,← map_intCast (C : R →+* R[X]),←map_mul,
      coeff_add,coeff_C_mul_X_pow,ih]
    simp only [byClass,List.filter_cons,Nat.beq_eq]
    by_cases ht : d = degreeSum v a.indices
    · rw [ite_eq_left ht,ite_eq_left ht.symm]
      rfl
    · rw [ite_eq_right ht,ite_eq_right (Ne.symm ht),zero_add]

#print axioms shape_combine
#print axioms value_scaled
end
end MultiplicationBudget.PencilJac
