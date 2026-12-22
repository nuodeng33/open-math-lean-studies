module

public import StructureCompetition.PencilSelection.ResponseBound

/-!
# A rational calculus for trial coefficients

PAIR-OBSTRUCTION.md §5. A certificate expresses a scalar function
by finite arithmetic on linear forms with totalized inverse. Each
inverse has a nonzero value of its denominator at the base point.
This supplies a local derivative and retains a global expression.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

inductive TrialScalar (x : TrialSpace) : (TrialSpace → ℝ) → Prop where
  | const (a : ℝ) : TrialScalar x (fun _ => a)
  | linear (f : TrialSpace →L[ℝ] ℝ) : TrialScalar x (fun y => f y)
  | add {f g} : TrialScalar x f → TrialScalar x g → TrialScalar x (fun y => f y + g y)
  | mul {f g} : TrialScalar x f → TrialScalar x g → TrialScalar x (fun y => f y * g y)
  | inv {f} : TrialScalar x f → f x ≠ 0 → TrialScalar x (fun y => (f y)⁻¹)

variable {x : TrialSpace} {f g : TrialSpace → ℝ}

theorem TrialScalar.smooth (h : TrialScalar x f) : ContDiffAt ℝ 1 f x := by
  induction h with
  | const => exact contDiffAt_const
  | linear l => exact l.contDiff.contDiffAt
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | inv _ hn hf => exact hf.inv hn

theorem TrialScalar.congr (h : TrialScalar x f) (he : ∀ y, f y = g y) : TrialScalar x g :=
  funext he ▸ h

theorem TrialScalar.neg (h : TrialScalar x f) : TrialScalar x (fun y => -f y) :=
  ((TrialScalar.const (-1)).mul h).congr (fun _ => neg_one_mul _)

theorem TrialScalar.sub (h : TrialScalar x f) (h' : TrialScalar x g) :
    TrialScalar x (fun y => f y - g y) :=
  (h.add h'.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem TrialScalar.div (h : TrialScalar x f) (h' : TrialScalar x g) (hn : g x ≠ 0) :
    TrialScalar x (fun y => f y / g y) :=
  (h.mul (h'.inv hn)).congr (fun _ => (div_eq_mul_inv ..).symm)

theorem TrialScalar.div_const (h : TrialScalar x f) (c : ℝ) :
    TrialScalar x (fun y => f y / c) :=
  (h.mul (TrialScalar.const _)).congr (fun _ => (div_eq_mul_inv ..).symm)

theorem TrialScalar.pow (h : TrialScalar x f) (n : ℕ) :
    TrialScalar x (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n ih => exact (ih.mul h).congr (fun y => (pow_succ (f y) n).symm)

theorem trial_sum {ι : Type*} {f : ι → TrialSpace → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, TrialScalar x (f i)) : TrialScalar x (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert ha]
    exact h.1.add (ih h.2)

def TrialRows (x : TrialSpace) (p : TrialSpace → ℝ[X]) :=
  ∀ k : ℕ, TrialScalar x (fun y => (p y).coeff k)

variable {p q : TrialSpace → ℝ[X]}

theorem trial_const (x : TrialSpace) (p : ℝ[X]) : TrialRows x (fun _ => p) :=
  fun _ => .const _

theorem TrialRows.add (hp : TrialRows x p) (hq : TrialRows x q) :
    TrialRows x (fun y => p y + q y) :=
  fun k => ((hp k).add (hq k)).congr (fun _ => (coeff_add ..).symm)

theorem TrialRows.sub (hp : TrialRows x p) (hq : TrialRows x q) :
    TrialRows x (fun y => p y - q y) :=
  fun k => ((hp k).sub (hq k)).congr (fun _ => (coeff_sub ..).symm)

theorem TrialRows.mul (hp : TrialRows x p) (hq : TrialRows x q) :
    TrialRows x (fun y => p y * q y) := by
  intro k
  simp only [coeff_mul]
  exact trial_sum _ (fun i _ => (hp i.1).mul (hq i.2))

theorem TrialRows.scale (hp : TrialRows x p) (hf : TrialScalar x f) :
    TrialRows x (fun y => C (f y) * p y) :=
  fun k => (hf.mul (hp k)).congr (fun _ => (coeff_C_mul ..).symm)

end
end StructureCompetition.PencilSelection
