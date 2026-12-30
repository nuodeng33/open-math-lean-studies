import KSFinalCrPatterns

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


theorem dual_trace (a x : Mat N) :
    (a * (adjoint C hc).ρ x).trace = ((adjoint C hc).ρ a*x).trace := by
  rw [← adjoint_trace C hc (a * (adjoint C hc).ρ x),Adjoint.reverse,
    Adjoint.involutive,Matrix.trace_mul_comm]

def invariant := ∀ z∈H, (adjoint C hc).ρ z ∈ H

theorem reverse (hρ : invariant C hc H) : (adjoint C hc).ρ ∈ stable (forms C hc H) := by
  let J := adjoint C hc
  apply preserves
  rintro A ⟨a,ha,b,hb,h⟩
  rcases h with rfl|rfl|rfl
  · refine ⟨J.ρ b,hρ _ hb,J.ρ a,hρ _ ha,Or.inr (Or.inl ?_)⟩
    apply LinearMap.ext
    intro x
    change J.ρ (a*x*b) = J.ρ b * J.ρ x * J.ρ a
    rw [J.reverse,J.reverse,mul_assoc]
  · refine ⟨J.ρ b,hρ _ hb,J.ρ a,hρ _ ha,Or.inl ?_⟩
    apply LinearMap.ext
    intro x
    change J.ρ (a*J.ρ x*b) = J.ρ b * x * J.ρ a
    rw [J.reverse,J.reverse,J.involutive,mul_assoc]
  · refine ⟨a,ha,J.ρ b,hρ _ hb,Or.inr (Or.inr ?_)⟩
    exact LinearMap.ext fun x => map_smul J.ρ (a*x).trace b

theorem trace (hρ : invariant C hc H) :
    (tr ℚ N).smulRight (1:Mat N) ∈ stable (forms C hc H) := by
  let J := adjoint C hc
  apply preserves
  rintro A ⟨a,ha,b,hb,h⟩
  rcases h with rfl|rfl|rfl
  · refine ⟨b*a,H.mul_mem hb ha,1,H.one_mem,Or.inr (Or.inr ?_)⟩
    apply LinearMap.ext
    intro x
    change (a*x*b).trace • (1:Mat N) = (b*a*x).trace • 1
    rw [Matrix.trace_mul_comm,mul_assoc]
  · refine ⟨J.ρ (b*a),hρ _ (H.mul_mem hb ha),1,H.one_mem,Or.inr (Or.inr ?_)⟩
    apply LinearMap.ext
    intro x
    change (a*J.ρ x*b).trace • (1:Mat N) = (J.ρ (b*a)*x).trace • 1
    rw [Matrix.trace_mul_comm,← mul_assoc,dual_trace]
  · refine ⟨a,ha,b.trace • 1,H.smul_mem H.one_mem _,Or.inr (Or.inr ?_)⟩
    apply LinearMap.ext
    intro x
    change ((a*x).trace • b).trace • (1:Mat N) = (a*x).trace • (b.trace • 1)
    rw [Matrix.trace_smul,smul_eq_mul,smul_smul]

theorem normal (hρ : invariant C hc H) :
    (free C hc H).toSubmodule ≤ forms C hc H := by
  have hi : free C hc H ≤ stable (forms C hc H) := by
    apply Algebra.adjoin_le
    rintro A (rfl|rfl|⟨z,hz,h⟩)
    · exact reverse _ _ _ hρ
    · exact trace _ _ _ hρ
    rcases h with rfl|rfl
    exact left _ _ _ _ hz
    exact right _ _ _ _ hz
  intro A hA
  have h1 : (1:Op N) ∈ forms C hc H := by
    refine Submodule.subset_span ⟨1,H.one_mem,1,H.one_mem,Or.inl ?_⟩
    apply LinearMap.ext
    intro x
    rw [sand_val,one_apply_eq_self,one_mul,mul_one]
  have hh : A*1∈forms C hc H := hi hA 1 h1
  rwa [mul_one] at hh

end Criterion
end
end KSFinal
