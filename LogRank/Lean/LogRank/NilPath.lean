module

public import LogRank.NilProjection

/-! Lift the recursion to an exact polynomial on every two-point cube, including the limit at zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix MvPolynomial
variable [Fintype Z]

def PathFit (d k : ℕ) (S : Finset Z) (f : ℝ → Key Z d → ℝ) : Prop :=
  Continuous f ∧ (∀ t, DegreeLE (f t) k) ∧ (∀ t, f t (empty Z d) = 0) ∧
    ∀ (t : ℝ) (x : Z → ℝ), (∀ i, x i ^ 2 = t * x i) →
      Jet.eval x ⬝ᵥ f t = ∏ i ∈ S, x i

theorem atom_path (hd : 1 ≤ d) (i : Z) :
    ∃ f : ℝ → Key Z d → ℝ, PathFit d 1 {i} f ∧ ordinary (f 0) = X i := by
  obtain ⟨f,hf,h₀,he⟩ := realize_X hd i
  refine ⟨fun _ => f,⟨continuous_const,fun _ => hf,fun _ => h₀,?_⟩,he⟩
  intro t x _
  rw [← ordinary_eval,he,eval_X,prod_singleton]

omit [Fintype Z] in
theorem prod_rule {x : Z → ℝ} {t : ℝ} (h : ∀ i, x i ^ 2 = t*x i)
    (S : Finset Z) : (∏ i ∈ S, x i)^2 = t^S.card * ∏ i ∈ S, x i := by
  rw [← prod_pow]
  simp only [h,prod_mul_distrib,prod_const]

theorem cross_rule {a b t : ℝ} (q : ℝ) (ht : t < 1) (ha : a^2 = q*a) (hb : b^2 = q*b) :
    (1-t)⁻¹ * ((-t*b+a) * (a+b-q)) = a*b := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht.ne')
  rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr ht.ne')]
  linear_combination ha - t * hb

theorem continuous_concat {U : Type} [TopologicalSpace U] {f g : U → Key Z d → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => concat (f t) (g t)) := by
  apply continuous_pi
  intro a
  change Continuous (fun t => ∑ p : Duo Z d, merge Z d a p * (f t p.1 * g t p.2))
  apply continuous_finsetSum
  intro p _
  exact continuous_const.mul (((continuous_apply p.1).comp hf).mul
    ((continuous_apply p.2).comp hg))

end LogRank.NilTest
