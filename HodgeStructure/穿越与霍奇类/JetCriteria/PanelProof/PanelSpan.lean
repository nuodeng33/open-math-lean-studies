import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms

/-! The index permits duplicate and linearly dependent generators. -/
namespace PanelSpan
open Module
variable {k A R : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup R] [Module k R] {e : ℕ}

noncomputable def outside (W : Submodule k R) (f : Fin e → A →ₗ[k] R) :
    A →ₗ[k] (Fin e → R ⧸ W) :=
  LinearMap.pi fun i => W.mkQ.comp (f i)

theorem included (W : Submodule k R) (f : Fin e → A →ₗ[k] R) (a : A) :
    a ∈ (outside W f).ker ↔ ∀ i, f i a ∈ W := by
  simp [outside,LinearMap.mem_ker,funext_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem loss [Module.Finite k R] (W : Submodule k R) (f : Fin e → A →ₗ[k] R) :
    finrank k (A ⧸ (outside W f).ker) ≤ e * finrank k (R ⧸ W) := by
  rw [(outside W f).quotKerEquivRange.finrank_eq]
  refine ((outside W f).range.finrank_le).trans ?_
  rw [Module.finrank_pi_fintype k (M:=fun _ : Fin e => R ⧸ W)]
  simp

theorem keep [Module.Finite k R] {b : ℕ} (W : Submodule k R)
    (f : Fin e → A →ₗ[k] R) (small : finrank k (R ⧸ W) ≤ b) :
    ∃ U : Submodule k A, finrank k (A ⧸ U) ≤ e*b ∧
       (∀ a, a ∈ U ↔ ∀ i, f i a ∈ W) :=
   ⟨_,(loss W f).trans (Nat.mul_le_mul_left _ small),included W f⟩

end PanelSpan
