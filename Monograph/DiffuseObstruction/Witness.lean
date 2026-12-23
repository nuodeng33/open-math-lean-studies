module

public import DiffuseObstruction.Conflict

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open Polynomial SecondTerm Filter

/-- The field, route, cut, finite probability space and law may all
depend on n. Labels need only lie among the original pivot degrees. -/
def Witness (n r : ℕ) (γ C₀ C η : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (P : Route F) (b : ℕ) (y : F[X]),
    P.Valid b n ∧ y ∈ P.V n ∧ y.natDegree = r ∧
    AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) ∧
    ∃ p : ℕ, (p:ℝ) ≤ (1-γ)*n ∧
    ∃ (A : Type) (_ : Fintype A) (x : A → ℕ) (μ : A → ℝ), Probability μ ∧
      (∀ i, x i ∈ P.old p) ∧
      (∀ z, weightAt x μ z ≤ C₀/n) ∧
      ∀ L : ℕ, C*T n ≤ L → ∀ z, convolution x μ L z ≤ (n:ℝ)^(-(2+η))

variable {γ C₀ C η : ℝ}

theorem bounded (D C₀ : ℝ) (hg : 0 < γ) (hp : 0 ≤ C) (he : 0 < η) :
    ∃ N : ℕ, ∀ n r : ℕ, Witness n r γ C₀ C η →
      ((totalCost n-r:ℕ):ℝ)*T n ≤ D*(n:ℝ)^2 → n ≤ N := by
  obtain ⟨K,k⟩ := exists_nat_gt D
  obtain ⟨h,R,j,par⟩ := parameters K hg hp C₀ he
  obtain ⟨N,large⟩ := eventually_atTop.mp par.windows
  refine ⟨N,?_⟩
  intro n r point gap
  by_contra! overrun
  obtain ⟨F,_,_,P,b,y,good,hit,deg,ind,p,early,A,_,x,μ,prob,src,mass,tail⟩ := point
  have le := gap.trans (mul_le_mul_of_nonneg_right k.le (sq_nonneg _))
  exact weighted_conflict par (large n overrun.le) early le (branches good hit deg ind)
    (good.charges_le hit deg ind) x prob src mass tail

theorem real_law {F : Type} [Field F] [CharZero F]
    {P : Route F} {b n r p : ℕ} {y : F[X]} (good : P.Valid b n) (hit : y ∈ P.V n)
    (deg : y.natDegree = r)
    (ind : AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val))
    (early : (p:ℝ) ≤ (1-γ)*n)
    {S : Finset ℕ} (sub : S ⊆ P.old p) {μ : S → ℝ} (prob : Probability μ)
    (mass : ∀ z, μ z ≤ C₀/n) (nonneg : 0 ≤ C₀)
    (tail : ∀ L : ℕ, C*T n ≤ L → ∀ z, convolution (fun i : S => i.val) μ L z ≤
      (n:ℝ)^(-(2+η))) : Witness n r γ C₀ C η := by
  refine ⟨F,inferInstance,inferInstance,P,b,y,good,hit,deg,ind,p,early,S,inferInstance,
    Subtype.val,μ,prob,fun i => sub i.property,?_,tail⟩
  intro z
  unfold weightAt
  by_cases hz : z ∈ S
  · let a : S := ⟨z,hz⟩
    rw [sum_eq_single a]
    · simpa [a] using mass a
    · exact fun i _ ne => ite_eq_right (fun h => ne (Subtype.ext h))
    simp
  have no (i : S) : i.val ≠ z := fun eq => hz (eq ▸ i.property)
  simp only [ite_eq_right (no _),sum_const_zero]
  positivity

end
end MultiplicationBudget.DiffuseObstruction
