import KSFinalGfSigns
import Mathlib.Tactic.Ring

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

/-- After reordering, each internal vertex gives two adjacent
two-dimensional entries. All free boundary slots are carried by R. -/
abbrev Row (R : Type*) (n : ℕ) := (Fin n → Bool × Bool) → R → ℚ

def entry (a : Bool × Bool) : ℚ :=
  if a.1 then (if a.2 then 0 else -1) else (if a.2 then 1 else 0)

variable {R : Type*} {n : ℕ}

def insertPair (x : Row R n) : Row R (n+1) :=
  fun v r => entry (v 0) / 2 * x (Fin.tail v) r

def contract (y : Row R (n+1)) : Row R n :=
  fun v r => y (Fin.cons (false,true) v) r - y (Fin.cons (true,false) v) r

theorem pair (x : Row R n) : contract (insertPair x) = x := by
  funext v r
  simp [contract,insertPair,entry]
  ring

def insertAll : (n : ℕ) → (R → ℚ) → Row R n
  | 0, x => fun _ => x
  | n+1, x => insertPair (insertAll n x)

def projectAll : (n : ℕ) → Row R n → (R → ℚ)
  | 0, x => x (fun i => Fin.elim0 i)
  | n+1, x => projectAll n (contract x)

theorem split (n : ℕ) (x : R → ℚ) : projectAll n (insertAll n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [insertAll,projectAll,pair,ih]

theorem split_linear (n : ℕ) (a : ℚ) (x y : R → ℚ) :
    insertAll n (a • x + y) = a • insertAll n x + insertAll n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [insertAll,ih,insertAll,insertAll]
    funext v r
    simp only [insertPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem project_linear (n : ℕ) (a : ℚ) (x y : Row R n) :
    projectAll n (a • x + y) = a • projectAll n x + projectAll n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : contract (a • x + y) = a • contract x + contract y := by
      funext v r
      simp only [contract,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [projectAll,e,ih,projectAll,projectAll]

end GraphFour
end KSFinal
