module

public import ABCCommon.Programs
public import Mathlib.Topology.Algebra.Polynomial

/-! Coefficientwise continuity of the operations on a common real register. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

def ContRows {α : Type*} [TopologicalSpace α] (f : α → ℝ[X]) :=
  ∀ i : ℕ, Continuous (fun z => (f z).coeff i)

variable {α : Type*} [TopologicalSpace α] {f g : α → ℝ[X]} {t : α → ℝ} {n : ℕ}

lemma cont_fixed (p : ℝ[X]) : ContRows (fun _ : α => p) := fun _ => continuous_const

lemma cont_C (ht : Continuous t) : ContRows (fun z => C (t z)) := by
  intro i
  by_cases h : i = 0
  · simpa [h]
  simp only [coeff_C,ite_eq_right h]
  exact continuous_const

lemma ContRows.add (hf : ContRows f) (hg : ContRows g) :
    ContRows (fun z => f z + g z) := by
  intro i
  simp only [coeff_add]
  exact (hf i).add (hg i)

lemma ContRows.sub (hf : ContRows f) (hg : ContRows g) :
    ContRows (fun z => f z - g z) := by
  intro i
  simp only [coeff_sub]
  exact (hf i).sub (hg i)

lemma ContRows.smul (hf : ContRows f) (ht : Continuous t) :
    ContRows (fun z => t z • f z) := by
  intro i
  simp only [smul_eq_C_mul,coeff_C_mul]
  exact ht.mul (hf i)

lemma ContRows.mul (hf : ContRows f) (hg : ContRows g) :
    ContRows (fun z => f z * g z) := by
  intro i
  simp only [coeff_mul]
  apply continuous_finsetSum
  exact fun _ _ => (hf _).mul (hg _)

lemma ContRows.pow (hf : ContRows f) (k : ℕ) : ContRows (fun z => f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (cont_fixed (α := α) 1)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma ContRows.vec (hf : ContRows f) (n : ℕ) :
    Continuous (fun z => ABCCommon.vec n (f z)) := continuous_pi (fun _ => hf _)

lemma ContRows.sum {ι : Type*} {F : ι → α → ℝ[X]} (s : Finset ι)
    (h : ∀ i ∈ s, ContRows (F i)) : ContRows (fun z => ∑ i ∈ s, F i z) := by
  intro j
  simp only [finsetSum_coeff]
  exact continuous_finsetSum _ (fun i hi => h i hi j)

end
end MultiplicationBudget.ABCCommon
