module

public import LogRank.IvoryBase

/-! The lifted operator is contractive and preserves the empty-row constraint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ivory

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Fold

variable {Z V : Type} [Fintype Z] [Fintype V] {d : ℕ} {P : Op Z d}

omit [Fintype Z] in
theorem pull_inject (d : ℕ) (e : Z ↪ V) :
    (inject d e)ᵀ * inject d e = 1 := by
  ext a b
  change ((inject d e)ᵀ *ᵥ (inject d e).col b) a = _
  rw [inject_pull]
  simp [Matrix.col_apply,inject,Matrix.one_apply]

theorem pull_lift (e : Z ↪ V) (P : Op Z d) :
    (inject d e)ᵀ * lift e P = P * (inject d e)ᵀ := by
  rw [lift,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one]
  simp only [← Matrix.mul_assoc,pull_inject,Matrix.one_mul,sub_self,add_zero]

theorem lift_empty (e : Z ↪ V) (hp : ∀ i, P (empty Z d) i = 0) (i : Key V d) :
    lift e P (empty V d) i = 0 := by
  have hu : ((inject d e)ᵀ * lift e P) (empty Z d) i = 0 := by
    rw [pull_lift,Matrix.mul_apply]
    exact sum_eq_zero fun j _ => by rw [hp,zero_mul]
  change ((inject d e)ᵀ *ᵥ (lift e P).col i) (empty Z d) = 0 at hu
  rw [inject_pull,along_empty] at hu
  exact hu

theorem lift_short (e : Z ↪ V) (hp : Contractive P) : Contractive (lift e P) := by
  intro v
  let x := (inject d e)ᵀ *ᵥ v
  have he : lift e P *ᵥ v = v - inject d e *ᵥ (x - P *ᵥ x) := by
    unfold x lift
    simp only [add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_sub]
    abel
  change en (lift e P *ᵥ v) ≤ en v
  rw [he,en_sub,inject_en,adjoint]
  change en v + en (x - P *ᵥ x) - 2 * (x ⬝ᵥ (x - P *ᵥ x)) ≤ en v
  rw [en_sub,dotProduct_sub]
  unfold en
  have hh : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := hp x
  linarith only [hh]

end LogRank.Ivory
