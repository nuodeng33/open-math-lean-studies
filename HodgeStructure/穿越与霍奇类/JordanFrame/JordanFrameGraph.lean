import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

noncomputable section
namespace JordanFrame
abbrev Sq (R : Type*) (k : ℕ) := Matrix (Fin k) (Fin k) R

def Stays (k : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, k ≤ i → k ≤ f i

def graph (R : Type*) [Zero R] [One R] (k : ℕ) (f : ℕ → ℕ) : Sq R k :=
  Matrix.of fun i j => if f j = i then 1 else 0

variable (R : Type*) [CommRing R] {k : ℕ} {f g : ℕ → ℕ}

theorem entry (i j : Fin k) : graph R k f i j = if f j = i then 1 else 0 := rfl

theorem chain_law (hf : Stays k f) (g : ℕ → ℕ) :
    graph R k f * graph R k g = graph R k (f ∘ g) := by
  ext i j
  rw [Matrix.mul_apply,entry,Function.comp_apply]
  by_cases h : g j < k
  · let t : Fin k := ⟨g j,h⟩
    rw [Finset.sum_eq_single t]
    · rw [entry,entry,ite_eq_left (show g j = t.val from rfl),mul_one]
    · intro a _ ha
      rw [entry,entry,ite_eq_right (show g j ≠ a.val from
        fun q => ha (Fin.ext (q.symm.trans (show g j = t.val from rfl)))),mul_zero]
    · simp
  · have h' := hf (g j) (by omega)
    rw [ite_eq_right (show f (g j) ≠ i.val by omega)]
    apply Finset.sum_eq_zero
    intro a _
    rw [entry,entry,ite_eq_right (show g j ≠ a.val by omega),mul_zero]

theorem chain_eq (h : ∀ i, i<k → f i = g i) : graph R k f = graph R k g := by
  ext i j
  rw [entry,entry,h _ j.isLt]

theorem chain_empty (h : ∀ j, j<k → k ≤ f j) : graph R k f = 0 := by
  ext i j
  rw [entry,Matrix.zero_apply,ite_eq_right (show f j ≠ i.val by have := h _ j.isLt; omega)]

theorem chain_id : graph R k id = 1 := by
  ext i j
  rw [entry,id_eq,Matrix.one_apply]
  simp [Fin.val_inj,eq_comm]

end JordanFrame
