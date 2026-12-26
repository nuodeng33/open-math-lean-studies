module

public import MeanPair.Normalize

/-! MEAN-PAIR. Coefficientwise differentiability of multiplication, division and the formal root jet. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

def Smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : Y) (f : Y → ℝ[X]) :=
  ∀ i : ℕ, ContDiffAt ℝ 1 (fun z => (f z).coeff i) x

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {x : Y} {f g a : Y → ℝ[X]} {u : Y → ℝ}

lemma smooth_fixed (p : ℝ[X]) : Smooth x (fun _ => p) := fun _ => contDiffAt_const

lemma Smooth.add (hf : Smooth x f) (hg : Smooth x g) :
    Smooth x (fun z => f z + g z) := by
  intro i
  simp only [coeff_add]
  exact (hf i).add (hg i)

lemma Smooth.sub (hf : Smooth x f) (hg : Smooth x g) :
    Smooth x (fun z => f z - g z) := by
  intro i
  simp only [coeff_sub]
  exact (hf i).sub (hg i)

lemma Smooth.cmul (hf : Smooth x f) (hu : ContDiffAt ℝ 1 u x) :
    Smooth x (fun z => C (u z)*f z) := by
  intro i
  simp only [coeff_C_mul]
  exact hu.mul (hf i)

lemma Smooth.mul (hf : Smooth x f) (hg : Smooth x g) :
    Smooth x (fun z => f z*g z) := by
  intro i
  simp only [coeff_mul]
  exact ContDiffAt.sum fun j _ => (hf j.1).mul (hg j.2)

lemma Smooth.sq (hf : Smooth x f) : Smooth x (fun z => f z^2) := by
  simpa only [pow_two] using hf.mul hf

lemma Smooth.adjust (hf : Smooth x f) (hg : Smooth x g) (ha : Smooth x a) (n i : ℕ) :
    Smooth x (fun z => MeanPair.adjust n i (f z) (g z) (a z)) :=
  ha.add ((smooth_fixed _).cmul ((hf.sub (hg.mul ha)) (n+i)))

lemma Smooth.division (hf : Smooth x f) (hg : Smooth x g) (n : ℕ) :
    Smooth x (fun z => quotient n (f z) (g z)) :=
  hf.adjust hg (hf.adjust hg (hf.adjust hg (hf.adjust hg (smooth_fixed _) n 3) n 2) n 1) n 0

lemma Smooth.root (hf : Smooth x f) (n : ℕ) : Smooth x (fun z => partialRoot (f z) n) := by
  induction n with
  | zero => exact smooth_fixed _
  | succ n ih =>
    have hh := (hf.sub ih.sq) (8+(7-n))
    have hc : ContDiffAt ℝ 1 (fun z => (f z - partialRoot (f z) n^2).coeff (8+(7-n))/2) x :=
      hh.div_const _
    exact ih.add ((smooth_fixed _).cmul hc)

lemma Smooth.octic (hf : Smooth x f) : Smooth x (fun z => MeanPair.octic (f z)) :=
  hf.root 8

end
end MultiplicationBudget.MeanPair
