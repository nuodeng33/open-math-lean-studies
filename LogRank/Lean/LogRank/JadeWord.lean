module

public import LogRank.JadePolar
public import LogRank.JadeSingle

/-! Apply real diagonal maximization to the physical word product, with no polarization loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def evaluate (H : Op Z d) (f : Coef Z d) (x : Fin s → Coef Z d) :=
  f ⬝ᵥ mixChain (fun i => H *ᵥ x i)

def action (H : Op Z d) : Coef Z d →ₗ[ℝ] R₁ Z d :=
  (coeff₁ Z d).symm.toLinearMap.comp H.mulVecLin

theorem value_eq (H : Op Z d) (f : Coef Z d) (x : Fin s → Coef Z d) :
    value (action H) (pair₁ f) x = |evaluate H f x| := by
  rw [value,pair₁_apply,coeff₁_prod]
  simp only [action,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
    Matrix.mulVecLin_apply,evaluate]

theorem peak (H : Op Z d) (f : Coef Z d) (hs : 1 ≤ s) :
    ∃ v, en v ≤ 1 ∧ ∀ x : Fin s → Coef Z d, (∀ i, en (x i) ≤ 1) →
      |evaluate H f x| ≤ |read (spike (H *ᵥ v)) f s (fun _ => empty Z d)| := by
  have hg : Continuous (value (s := s) (action H) (pair₁ f)) := by
    rw [funext (value_eq (s := s) H f)]
    have h₁ (i : Fin s) : Continuous (fun x : Fin s → Coef Z d => H *ᵥ x i) :=
      (continuous_const (y := H)).matrix_mulVec (continuous_apply i)
    have h₂ := NilTest.cont_chain _ h₁
    unfold evaluate
    exact ((continuous_const (y := f)).dotProduct h₂).abs
  obtain ⟨v,hv,h⟩ := diagonalize (action H) (pair₁ f) hg hs
  refine ⟨v,hv,fun x hx => ?_⟩
  rw [← value_eq]
  apply (h x hx).trans_eq
  have he : (spike (H *ᵥ v)).col (empty Z d) = H *ᵥ v := by
    funext a
    simp [spike,vecMulVec_apply,Jet.one]
  rw [← pair₁_read]
  simp only [he,prod_const,card_univ,Fintype.card_fin]
  rfl

end LogRank.Jade
