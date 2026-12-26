module

public import Specialization.Constants

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule

variable {K : Type} [Field K] [CharZero K] {R : Subring K} {d : Diff K}
  {M H : Submodule R K} {x : K}

lemma holds (fix : ∀ a ∈ R, d a = 0) {A : Set K} (rest : ∀ a ∈ A, d a = 0) :
    ∀ u ∈ span R A, d u = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ mem => exact rest _ mem
  | zero => exact map_zero d
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul a y _ hy =>
    change d ((a:K)*y)=0
    rw [d.leibniz,hy,fix _ a.property,smul_zero,smul_zero,add_zero]

lemma extend_product (killed : ∀ a ∈ H, d a = 0) {v : K} (hv : v ∈ H*M) :
    v ∈ span (constants d) (M : Set K) := by
  refine Submodule.mul_induction_on
    (C := fun z => z ∈ span (constants d) (M : Set K)) hv ?_ ?_
  · intro a ha w hw
    exact Submodule.smul_mem _ (⟨a,killed _ ha⟩ : constants d) (subset_span hw)
  exact fun _ _ h g => Submodule.add_mem _ h g

/-- Dependence is tested directly with derivations. A homogeneous reduction
forces every coefficient to be algebraic over the field of constants. -/
theorem forced (fix : ∀ a ∈ R, d a = 0) (killed : ∀ a ∈ H, d a = 0)
    (fg : M.FG) (h : ∃ n : ℕ, M^(n+1) ≤ H*M^n) (hx : x ∈ M) : d x = 0 := by
  by_cases zero : x=0
  · rw [zero,map_zero]
  obtain ⟨n,hn⟩ := h
  let N := span (constants d) (↑(M^n) : Set K)
  have full : x^n ∈ N := subset_span (M.pow_mem_pow hx n)
  have nz : N ≠ ⊥ := by
    intro eq
    rw [eq,Submodule.mem_bot] at full
    exact pow_ne_zero n zero full
  have finite : N.FG := fg_enlarge fix (fg.pow _)
  apply integral_fixed
  apply isIntegral_of_smul_mem_submodule N nz finite
  intro u hu
  change x*u ∈ N
  change u ∈ span (constants d) (↑(M^n) : Set K) at hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    apply extend_product killed
    apply hn
    rw [pow_succ']
    exact mul_mem_mul hx hw
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ ha => rw [mul_smul_comm];exact Submodule.smul_mem _ a ha

end
end MultiplicationBudget.Specialization
