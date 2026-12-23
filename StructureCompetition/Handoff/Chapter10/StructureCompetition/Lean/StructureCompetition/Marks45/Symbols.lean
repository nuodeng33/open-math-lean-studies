module

public import StructureCompetition.Marks45.Regularity
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial coordinates for the four table entries and the chart

NIL-SECANT-44-CHECK.md §§1,7. Keep all four entries of the table
independent. Actual tables are a polynomial family, including τ = 0.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

abbrev TableEntries := ℝ × ℝ × ℝ × ℝ
abbrev Keys := Fin 4 ⊕ Fin 11 ⊕ Fin 13 ⊕ Fin 13 ⊕ Bool
abbrev Symbol := MvPolynomial Keys ℝ

def physicalTable (a b c τ : ℝ) : TableEntries :=
  (-a*τ^2,-b*τ^3,-c*τ^4,τ^4)

theorem table_zero (a b c : ℝ) : physicalTable a b c 0 = 0 := by
  simp [physicalTable]

def assign (s : TableEntries) (z : Chart) : Keys → ℝ
  | .inl i => ![s.1,s.2.1,s.2.2.1,s.2.2.2] i
  | .inr (.inl i) => z.1 i
  | .inr (.inr (.inl i)) => z.2.1 i
  | .inr (.inr (.inr (.inl i))) => z.2.2.1 i
  | .inr (.inr (.inr (.inr false))) => z.2.2.2.1
  | .inr (.inr (.inr (.inr true))) => z.2.2.2.2

def specialize (s : TableEntries) (z : Chart) : Symbol →+* ℝ :=
  MvPolynomial.eval (assign s z)

def tabVar (i : Fin 4) : Symbol := MvPolynomial.X (.inl i)
def sharedVar (i : Fin 11) : Symbol := MvPolynomial.X (.inr (.inl i))
def offsetVar (i : Fin 13) : Symbol := MvPolynomial.X (.inr (.inr (.inl i)))
def slopeVar (i : Fin 13) : Symbol := MvPolynomial.X (.inr (.inr (.inr (.inl i))))
def lastVar (i : Bool) : Symbol := MvPolynomial.X (.inr (.inr (.inr (.inr i))))

theorem key_count : Fintype.card Keys = 43 := by
  simp [Keys]

theorem assign_smooth (i : Keys) :
    ContDiff ℝ ω (fun x : TableEntries × Chart => assign x.1 x.2 i) := by
  rcases i with i|i|i|i|i
  · fin_cases i <;> simp [assign] <;> fun_prop
  · simp only [assign];fun_prop
  · simp only [assign];fun_prop
  · simp only [assign];fun_prop
  cases i <;> simp only [assign] <;> fun_prop

theorem symbol_smooth (f : Symbol) :
    ContDiff ℝ ω (fun x : TableEntries × Chart => specialize x.1 x.2 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [specialize,MvPolynomial.eval_C];exact contDiff_const
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp =>
    simp only [specialize,map_mul,MvPolynomial.eval_X]
    exact hp.mul (assign_smooth i)

end
end StructureCompetition.Marks45
