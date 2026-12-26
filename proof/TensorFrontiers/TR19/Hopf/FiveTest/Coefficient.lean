module

public import TensorFrontiers.TR19.Hopf.FiveTest.Doubling
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Matrix.Mul

/-!
# Five-factor parity check

The exponent vector is (2,1,c-1,2,c-1) for the two trilinear evaluations
and the orthogonality constraint. Repeated forms are reduced in groups of
four and two before the final kernel calculation.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Hopf.FiveTest

open Many

def shape (c : ℕ) : Fin 5 → ℕ := ![3,2,c,3,c]

abbrev size (c : ℕ) := (c+1) + (c+1) + 1

def first : Rule 5 := ![true,true,true,false,false]
def second : Rule 5 := ![true,false,false,true,true]
def orth : Rule 5 := ![false,true,false,true,false]

def rule (c : ℕ) : Fin (size c) → Rule 5 :=
  Fin.snoc (Fin.append (fun _ : Fin (c+1) => first) (fun _ : Fin (c+1) => second)) orth

theorem positive {c : ℕ} (hc : c = 5 ∨ c = 6) : ∀ i, 0 < shape c i := by
  rcases hc with rfl | rfl <;> decide

theorem total {c : ℕ} (hc : c = 5 ∨ c = 6) :
    size c = ∑ i, (shape c i - 1) := by
  rcases hc with rfl | rfl <;> decide

theorem rule_list (c : ℕ) : List.ofFn (rule c) =
    List.replicate (c+1) first ++ List.replicate (c+1) second ++ [orth] := by
  rw [rule, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_fin_append, List.ofFn_const,
    List.concat_eq_append]

theorem coefficient {c : ℕ} (hc : c = 5 ∨ c = 6) :
    Many.coeff (List.ofFn (rule c)) (fun i => shape c i - 1) = 1 := by
  rw [rule_list]
  rcases hc with rfl | rfl
  · change Many.coeff
      (first :: first :: first :: first :: first :: first ::
       second :: second :: second :: second :: second :: second :: [orth])
      (fun i => shape 5 i - 1) = 1
    rw [four first, pair first, four second, pair second]
    decide +kernel
  · change Many.coeff
      (first :: first :: first :: first :: first :: first :: first ::
       second :: second :: second :: second :: second :: second :: second :: [orth])
      (fun i => shape 6 i - 1) = 1
    rw [four first, pair first, single first, four second, pair second, single second]
    decide +kernel

end TensorFrontiers.TR19.Hopf.FiveTest
