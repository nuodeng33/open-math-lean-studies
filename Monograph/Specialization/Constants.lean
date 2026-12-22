module

public import Specialization.Proper

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule
variable {K : Type} [Field K] [CharZero K] {d : Diff K} {x : K}

def constants (d : Diff K) : IntermediateField ℚ K where
  carrier := {x | d x = 0}
  zero_mem' := map_zero d
  one_mem' := d.map_one_eq_zero
  add_mem' := fun {x y} hx hy => show d (x+y) = 0 from by rw [map_add,hx,hy,add_zero]
  mul_mem' := fun {x y} hx hy => show d (x*y) = 0 from by
    rw [d.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  algebraMap_mem' := d.map_algebraMap
  inv_mem' := fun x hx => show d x⁻¹ = 0 from by rw [d.leibniz_inv,hx,smul_zero]

lemma integral_fixed (ha : IsIntegral (constants d) x) : d x = 0 := by
  let F := constants d
  let δ : Derivation F K K := Derivation.mk' (relative d (S := F) (fun _ h => h)) d.leibniz
  have sep := PerfectField.separable_of_irreducible (minpoly.irreducible ha)
  have ne := sep.aeval_derivative_ne_zero (minpoly.aeval F x)
  have eq := Derivation.comp_aeval_eq x δ (minpoly F x)
  rw [minpoly.aeval,map_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left ne

variable {R : Subring K} {M H : Submodule R K}

lemma span_scalars (fix : ∀ a ∈ R, d a = 0) {A : Set K} {u : K} (mem : u ∈ span R A) :
    u ∈ span (constants d) A := by
  induction mem using Submodule.span_induction with
  | mem _ h => exact subset_span h
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a _ _ h =>
    exact Submodule.smul_mem (span (constants d) A) (⟨a,fix _ a.property⟩ : constants d) h

lemma fg_enlarge (fix : ∀ a ∈ R, d a = 0) (fg : M.FG) :
    (span (constants d) (M : Set K)).FG := by
  obtain ⟨A,rfl⟩ := fg
  have eq : span (constants d) (↑(span R (A : Set K)) : Set K) =
      span (constants d) (A : Set K) := by
    apply le_antisymm
    · exact span_le.mpr fun _ hx => span_scalars fix hx
    exact span_mono (subset_span (R := R))
  rw [eq]
  exact fg_span A.finite_toSet

end
end MultiplicationBudget.Specialization
