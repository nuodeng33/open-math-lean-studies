module

public import LogRank.RootSelectGraph

/-! Orthogonal projection gives the exact minimum for all inputs of one row at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] {a : I → ℝ} {P : Matrix I U ℝ}

theorem project {Z : Type} [Fintype Z] (A : Matrix Z I ℝ) :
    ∃ D : Matrix Z Z ℝ, Moment.Contractive D ∧
      (∀ (z : Z → ℝ) (v : I → ℝ), Moment.test D z ≤ (z + A *ᵥ v) ⬝ᵥ (z + A *ᵥ v)) ∧
      (∀ z : Z → ℝ, ∃ v : I → ℝ, D *ᵥ z = z + A *ᵥ v) := by
  obtain ⟨B,hs,hh⟩ := Angle.projection A
  have he : A*B*(A*B) = A*B := by rw [← Matrix.mul_assoc,hh]
  let D := 1-A*B
  have hc : Moment.Contractive D := by
    intro w
    rw [Moment.test,show D = 1-A*B from rfl,Matrix.sub_mulVec,Matrix.one_mulVec]
    exact Jet.proj_residual hs he w
  refine ⟨D,hc,fun z v => ?_, fun z => ⟨-(B *ᵥ z),?_⟩⟩
  · have hv : D*A = 0 := by rw [show D = 1-A*B from rfl,Matrix.sub_mul,Matrix.one_mul,hh,sub_self]
    have hk := hc (z+A *ᵥ v)
    simpa only [Moment.test,mulVec_add,mulVec_mulVec,hv,Matrix.zero_mulVec,add_zero] using hk
  · rw [show D = 1-A*B from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_neg,Matrix.mulVec_mulVec,sub_eq_add_neg]

theorem optimizer (ha : ∀ i, 0 ≤ a i) (ht : 0 < t) (P : Matrix I U ℝ) :
    ∃ D : Matrix (I ⊕ U) I ℝ, Moment.Contractive D ∧
      (∀ b v, Moment.test D (weightedVec a b) ≤ RootPrice.price a P t b v) ∧
      ∀ b, ∃ v, RootPrice.price a P t b v = Moment.test D (weightedVec a b) := by
  obtain ⟨D,hd,hh,he⟩ := project (graph a P t)
  refine ⟨D*pad I U,?_,?_,?_⟩
  · intro z
    rw [Moment.test,← Matrix.mulVec_mulVec]
    exact (hd _).trans_eq (padCost z)
  · intro b v
    rw [Moment.test,← Matrix.mulVec_mulVec,← norm_graph ha ht P b v]
    exact hh _ (v-b)
  intro b
  obtain ⟨u,hu⟩ := he (pad I U *ᵥ weightedVec a b)
  refine ⟨u+b,?_⟩
  rw [Moment.test,← Matrix.mulVec_mulVec,hu,← norm_graph ha ht P b (u+b),add_sub_cancel_right]

end LogRank.RootSelect
