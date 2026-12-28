module

public import LogRank.TagDot

/-! Least energy in each interpolation fibre and the orthogonal cost of tag coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Jet Matrix Compression

variable {X Z J : Type} [Fintype Z] {d k : ℕ}

theorem minimize {p : Key Z d → ℝ} (hp : DegreeLE p k) (A : X → Z → ℝ) :
    ∃ v : Key Z d → ℝ, DegreeLE v k ∧
      v ∈ Submodule.span ℝ (Set.range fun i => Jet.trimEval k (A i)) ∧
      (∀ i, Jet.eval (A i) ⬝ᵥ v = Jet.eval (A i) ⬝ᵥ p) ∧
      ∀ g : Key Z d → ℝ, DegreeLE g k →
        (∀ i, Jet.eval (A i) ⬝ᵥ g = Jet.eval (A i) ⬝ᵥ p) →
        en v + en (v - g) = en g := by
  let b (i : X) : Key Z d → ℝ := trimEval k (A i)
  obtain ⟨P⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range b))
  let v := P.op *ᵥ p
  have hv : v ∈ Submodule.span ℝ (Set.range b) := P.image.le ⟨p, rfl⟩
  have hd : DegreeLE v k := span_degree (fun _ => trimEval_degree _ _) hv
  have he (i : X) : Jet.eval (A i) ⬝ᵥ v = Jet.eval (A i) ⬝ᵥ p := by
    have hi : b i ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rw [← trimEval_dot _ hd, ← trimEval_dot _ hp]
    change b i ⬝ᵥ (P.op *ᵥ p) = b i ⬝ᵥ p
    rw [Compression.adjoint, P.trans, P.fix hi]
  refine ⟨v, hd, hv, he, ?_⟩
  intro g hg hfit
  have ho (u : Key Z d → ℝ) (hu : u ∈ Submodule.span ℝ (Set.range b)) :
      u ⬝ᵥ v = u ⬝ᵥ g := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      rw [show b i = trimEval k (A i) from rfl, trimEval_dot _ hd, trimEval_dot _ hg,
        he, hfit]
    | zero => simp
    | add u w _ _ hu hw => rw [add_dotProduct, add_dotProduct, hu, hw]
    | smul c u _ hu => rw [smul_dotProduct, smul_dotProduct, hu]
  have hvv : en v = v ⬝ᵥ g := ho v hv
  rw [en_sub]
  linarith only [hvv]

variable [Fintype J]

theorem up_residual (v : Key (Z ⊕ J) d → ℝ) :
    en v = en (down v) + en (v - up J (down v)) := by
  rw [en_sub, up_en, up_dot]
  unfold en
  ring

theorem up_residual_le {v correction : Key (Z ⊕ J) d → ℝ}
    (h : en v ≤ en (up J (down v) + correction)) (hc : down correction = 0) :
    en (v - up J (down v)) ≤ en correction := by
  have he : en (up J (down v) + correction) = en (down v) + en correction := by
    rw [en, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (up J (down v)) correction, up_dot correction, hc, zero_dotProduct,
      add_zero, zero_add]
    exact congrArg (· + en correction) (up_en J (down v))
  rw [up_residual v, he] at h
  exact le_of_add_le_add_left h

end LogRank.NilTest
