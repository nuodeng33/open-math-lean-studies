module

public import Specialization.Powers

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {M H X : Submodule R K} {A : Finset K} {I : Ideal R}

lemma of_generators (sub : span R (A : Set K) ≤ M)
    (gens : ∀ x ∈ A, ∃ n : ℕ, x^(n+1) ∈ X*M^n) :
    ReducedPower M X (span R (A : Set K)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    rw [Finset.coe_empty,span_empty,pow_one]
    exact bot_le
  | @insert x A _ ih =>
    rw [Finset.coe_insert,span_insert] at sub ⊢
    obtain ⟨left,right⟩ := sup_le_iff.mp sub
    obtain ⟨n,hx⟩ := gens _ (Finset.mem_insert_self ..)
    exact ReducedPower.join left right (ReducedPower.single hx)
      (ih right (fun _ ha => gens _ (Finset.mem_insert_of_mem ha)))

lemma ideal_mul (I : Ideal R) (M N : Submodule R K) :
    (I • M)*N = I • (M*N) := Submodule.smul_assoc (I : Submodule R R) M N

/-- A homogeneous relation after reduction modulo a local maximal ideal
forces an exact containment of powers over the original ring. -/
theorem reduce_power (fg : M.FG) (small : I ≤ Ring.jacobson R)
    (reduced : ReducedPower M (H ⊔ I • M) M) :
    ∃ n : ℕ, M^(n+1) ≤ H*M^n := by
  obtain ⟨n,hn⟩ := reduced
  rw [Submodule.sup_mul,ideal_mul,←pow_succ'] at hn
  exact ⟨n,Submodule.le_of_le_smul_of_le_jacobson (fg.pow _) small hn⟩

theorem reduce_all {ι : Type} [Finite ι] {x : ι → K}
    (M : Submodule R K) (eq : M = span R (Set.range x)) (small : I ≤ Ring.jacobson R)
    (gens : ∀ j, ∃ n : ℕ, (x j)^(n+1) ∈ (H ⊔ I • M)*M^n) :
    ∃ n : ℕ, M^(n+1) ≤ H*M^n := by
  classical
  apply reduce_power (eq.symm ▸ fg_span (Set.finite_range x)) small
  let A := (Set.finite_range x).toFinset
  have he : span R (A:Set K) = M := by rw [eq]; simp [A]
  have hh : ReducedPower M (H ⊔ I • M) (span R (A : Set K)) := by
    apply of_generators he.le
    intro p hp
    obtain ⟨j,rfl⟩ := (Set.Finite.mem_toFinset (Set.finite_range x)).mp hp
    exact gens j
  rwa [he] at hh

end
end MultiplicationBudget.Specialization
