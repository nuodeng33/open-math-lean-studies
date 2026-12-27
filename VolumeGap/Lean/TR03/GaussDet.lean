module

public import TR03.GaussLaw
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith

/-! Square Gaussian matrices are nonsingular almost everywhere.
We rotate one extra real coordinate onto a direction with matrix part
proportional to the identity, then use the finite roots of the characteristic
polynomial. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

open WithLp
open scoped RealInnerProductSpace

private abbrev Extended (ι : Type) := EuclideanSpace ℝ (ι ⊕ Unit)

private def extend (x : ι → ℝ) (t : ℝ) : Extended ι :=
  toLp 2 (Sum.elim x (fun _ => t))

private def cut (z : Extended ι) : ι → ℝ := fun i => z.ofLp (.inl i)

omit [Fintype ι] in
private theorem add_axis (x : ι → ℝ) (t a : ℝ) (ha : a ≠ 0) :
    extend x t = extend x 0 + (t/a) • extend (0 : ι → ℝ) a := by
  ext i
  cases i
  · change x _ = x _ + t/a * 0
    simp
  · change t = 0 + t/a * a
    rw [zero_add,div_mul_cancel₀ _ ha]

private theorem extend_preserving :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => extend p.1 p.2)
      ((iid ι).prod (gaussianReal 0 1)) (stdGaussian (Extended ι)) := by
  have h₁ := (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  have h₂ := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ι ⊕ Unit => gaussianReal 0 1)
  have h₃ : MeasurePreserving (toLp 2) (iid (ι ⊕ Unit)) (stdGaussian (Extended ι)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  exact h₃.comp (h₂.comp ((MeasurePreserving.id (iid ι)).prod h₁))

private theorem cut_preserving :
    MeasurePreserving (cut (ι := ι)) (stdGaussian (Extended ι)) (iid ι) := by
  have hm : Measurable (cut (ι := ι)) := Measurable.of_eval (fun i => by
    unfold cut
    fun_prop)
  refine ⟨hm,?_⟩
  rw [← extend_preserving.map_eq,Measure.map_map hm extend_preserving.measurable]
  exact Measure.fst_prod

/-- A property which fails only finitely often on each line in one given
direction holds almost surely. This includes the zero direction when the
hypothesis by itself implies the property everywhere. -/
theorem line_ae (v : ι → ℝ) {p : (ι → ℝ) → Prop}
    (hm : MeasurableSet {x | p x})
    (hp : ∀ x, {t : ℝ | ¬ p (x + t • v)}.Finite) :
    ∀ᵐ x ∂iid ι, p x := by
  let y := extend v 1
  let a := ‖y‖
  have ha : a ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h
    have he := congrArg (fun z : Extended ι => z.ofLp (Sum.inr ())) h
    exact one_ne_zero (α := ℝ) he)
  let u := extend (0 : ι → ℝ) a
  have hu : ‖u‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq u,Fintype.sum_sum_type]
    simp [u,extend,a]
  let R : Extended ι ≃ₗᵢ[ℝ] Extended ι := (ℝ ∙ (u-y))ᗮ.reflection
  have hr : R u = y := Submodule.reflection_sub hu
  have hmR : MeasurePreserving R (stdGaussian (Extended ι)) (stdGaussian (Extended ι)) :=
    ⟨R.continuous.measurable,stdGaussian_map R⟩
  have h := cut_preserving.comp (hmR.comp extend_preserving)
  rw [← h.map_eq,ae_map_iff h.measurable.aemeasurable hm]
  apply (Measure.ae_prod_iff_ae_ae (h.measurable hm)).mpr
  refine ae_of_all _ fun x => ?_
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hin : Function.Injective (fun t : ℝ => t / a) := by
    intro s t hs
    exact (div_left_inj₀ ha).mp hs
  have hs := (hp (cut (R (extend x 0)))).preimage (Set.injOn_of_injective hin)
  rw [ae_iff]
  refine measure_mono_null ?_ (hs.measure_zero (gaussianReal 0 1))
  intro t
  change (¬ p (cut (R (extend x t)))) → ¬ p (cut (R (extend x 0)) + (t/a) • v)
  rw [add_axis x t a ha,map_add,map_smul,hr]
  exact id

theorem det_ne_ae [DecidableEq ι] :
    ∀ᵐ G ∂law ι ι, Matrix.det G ≠ 0 := by
  have h : MeasurableSet {A : Matrix ι ι ℝ | Matrix.det A ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const |>.measurableSet
  rw [← pack_preserving.map_eq,ae_map_iff measurable_pack.aemeasurable h]
  let v : ι × ι → ℝ := fun t => (1 : Matrix ι ι ℝ) t.1 t.2
  apply line_ae v (measurable_pack h)
  intro x
  refine (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-(pack x))).ne_zero).subset ?_
  intro t ht
  change ¬ (pack (x + t • v)).det ≠ 0 at ht
  change Polynomial.eval t (-(pack x)).charpoly = 0
  rw [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    sub_neg_eq_add,add_comm]
  exact not_not.mp ht

end TR03.Gauss
