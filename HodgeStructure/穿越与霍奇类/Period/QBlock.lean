import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Matrix Complex
open scoped ComplexConjugate

namespace MixedPeriods

abbrev Two := Fin 2
abbrev Tile := Matrix Two Two ℂ

def RealPos (z : ℂ) := ∃ a : ℝ, 0 ≤ a ∧ z = (a : ℂ)

theorem rpMul {z w : ℂ} (hz : RealPos z) (hw : RealPos w) : RealPos (z*w) := by
  obtain ⟨a,ha,rfl⟩ := hz
  obtain ⟨b,hb,rfl⟩ := hw
  exact ⟨a*b,mul_nonneg ha hb,(Complex.ofReal_mul a b).symm⟩

def Shape (A : Tile) : Prop := A 1 0 = -conj (A 0 1) ∧ A 1 1 = conj (A 0 0)

def tile (a b : ℂ) : Tile := !![a,b; -conj b,conj a]

variable {A B : Tile}

theorem tileShape (a b : ℂ) : Shape (tile a b) := ⟨rfl,rfl⟩

theorem readTile (h : Shape A) : A = tile (A 0 0) (A 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact h.1
  · exact h.2

theorem shapeSub (h : Shape A) (g : Shape B) : Shape (A-B) := by
  simp [Shape,h.1,h.2,g.1,g.2]
  ring

theorem shapeMul (h : Shape A) (g : Shape B) : Shape (A*B) := by
  simp [Shape,Matrix.mul_apply,Fin.sum_univ_two,h.1,h.2,g.1,g.2]
  ring

theorem shapeDet (h : Shape A) :
    det A = ((normSq (A 0 0) + normSq (A 0 1) : ℝ) : ℂ) := by
  rw [det_fin_two,h.1,h.2,mul_neg,sub_neg_eq_add,mul_conj,mul_conj,Complex.ofReal_add]

theorem tilePos (h : Shape A) : RealPos (det A) :=
  ⟨_,add_nonneg (normSq_nonneg _) (normSq_nonneg _),shapeDet h⟩

theorem tileNZ (h : Shape A) (ha : A ≠ 0) : det A ≠ 0 := by
  rw [shapeDet h,Ne,Complex.ofReal_eq_zero]
  intro hz
  have x := normSq_nonneg (A 0 0)
  have y := normSq_nonneg (A 0 1)
  have xz := normSq_eq_zero.mp (show normSq (A 0 0) = 0 by linarith)
  have yz := normSq_eq_zero.mp (show normSq (A 0 1) = 0 by linarith)
  apply ha
  rw [readTile h,xz,yz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tile]

theorem shapeInv (h : Shape A) : Shape A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two, shapeDet h]
  simp [Shape,h.1,h.2]

end MixedPeriods
