module

public import StructureCompetition.RealProjection.Maps
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
open StructureCompetition.RealProjection
noncomputable section

lemma pmap_pi {E ι F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Fintype ι] [DecidableEq ι]
    {f : E → ι → F} (hf : ∀ i : ι, PMap (fun x => f x i)) :
    PMap f := by
  have heq : f = fun x => ∑ i : ι, Pi.single i (f x i) := by
    funext x i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Pi.single_eq_of_ne' hji _
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [heq]
  exact PMap.sum Finset.univ fun i _ =>
    (PMap.linear (LinearMap.single ℝ (fun _ : ι => F) i)).comp (hf i)

lemma pmap_real_pi {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι]
    {f : E → ι → ℝ} (hf : ∀ i : ι, IsPoly (fun x => f x i)) :
    PMap f :=
  pmap_pi fun i => (hf i).as_map

lemma isPoly_coord {ι : Type*} (i : ι) :
    IsPoly (fun x : ι → ℝ => x i) :=
  (PMap.proj i).scalar

/-- Parameterized polynomial in `ℝ[X]` whose every coefficient `coeff k` is polynomial in `x : E`. -/
def IsPolyRows {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → ℝ[X]) : Prop :=
  ∀ k : ℕ, IsPoly (fun x => (P x).coeff k)

lemma isPolyRows_const {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : ℝ[X]) :
    IsPolyRows (fun _ : E => Q) :=
  fun k => IsPoly.const (Q.coeff k)

lemma isPolyRows_C {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : E → ℝ} (ha : IsPoly a) :
    IsPolyRows (fun x => C (a x)) := by
  intro k
  cases k with
  | zero =>
    have heq : (fun x => (C (a x)).coeff 0) = a := by funext x; exact coeff_C_zero
    rw [heq]; exact ha
  | succ m =>
    have heq : (fun x => (C (a x)).coeff (m + 1)) = fun _ => 0 := by
      funext x; exact coeff_C_succ
    rw [heq]; exact IsPoly.const 0

lemma isPolyRows_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E → ℝ[X]} (hP : IsPolyRows P) (hQ : IsPolyRows Q) :
    IsPolyRows (fun x => P x + Q x) := by
  intro k
  have heq : (fun x => (P x + Q x).coeff k) = fun x => (P x).coeff k + (Q x).coeff k := by
    funext x; exact coeff_add _ _ _
  rw [heq]
  exact (hP k).add (hQ k)

lemma isPolyRows_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E → ℝ[X]} (hP : IsPolyRows P) (hQ : IsPolyRows Q) :
    IsPolyRows (fun x => P x - Q x) := by
  intro k
  have heq : (fun x => (P x - Q x).coeff k) = fun x => (P x).coeff k - (Q x).coeff k := by
    funext x; exact coeff_sub _ _ _
  rw [heq]
  exact (hP k).sub (hQ k)

lemma isPolyRows_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E → ℝ[X]} (hP : IsPolyRows P) (hQ : IsPolyRows Q) :
    IsPolyRows (fun x => P x * Q x) := by
  intro k
  have heq : (fun x => (P x * Q x).coeff k) =
      fun x => ∑ ij ∈ Finset.antidiagonal k, (P x).coeff ij.1 * (Q x).coeff ij.2 := by
    funext x; exact coeff_mul _ _ _
  rw [heq]
  exact IsPoly.sum (Finset.antidiagonal k) fun ij _ => (hP ij.1).mul (hQ ij.2)

end
end MultiplicationBudget.DropUnion
