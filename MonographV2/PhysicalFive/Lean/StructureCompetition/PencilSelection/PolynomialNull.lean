module

public import StructureCompetition.PencilSelection.ChartSphere
public import StructureCompetition.RealProjection.AtZero

/-!
# A nonzero real polynomial vanishes on a null set

PAIR-OBSTRUCTION.md §6. Use lines through one point of nonzero
value. Almost every parameter on every line avoids the zero set.
Fubini and one invertible affine slice then transfer the conclusion
to any additive Haar measure on the finite-dimensional space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {a : E}

theorem polynomial_continuous (h : IsPoly f) : Continuous f := by
  induction h with
  | const => exact continuous_const
  | linear l => exact l.continuous_of_finiteDimensional
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

omit [FiniteDimensional ℝ E] in
theorem line_ae_ne (h : IsPoly f) (ha : f a ≠ 0) (x : E) :
    ∀ᵐ t : ℝ, f (a+t • x) ≠ 0 := by
  have hl : PMap (fun t : ℝ => a+t • x) :=
    (PMap.const _).add (PMap.smul IsPoly.real (PMap.const _))
  obtain ⟨p,hp⟩ := real_polynomial (h.comp hl)
  have hn : p ≠ 0 := by
    intro he
    exact ha (by simpa only [zero_smul,add_zero,he,eval_zero] using hp 0)
  rw [ae_iff]
  have he : {t : ℝ | ¬f (a+t • x) ≠ 0} = {t | p.IsRoot t} := by
    ext t
    simp only [Set.mem_ofPred_eq,not_not,hp,IsRoot.def]
  rw [he]
  exact (finite_setOfPred_isRoot hn).measure_zero _

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem polynomial_ae_ne (h : IsPoly f) (ha : f a ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have hs : MeasurableSet {z : E × ℝ | f (a+z.2 • z.1) ≠ 0} :=
    (isOpen_ne_fun ((polynomial_continuous h).comp
      (continuous_const.add (continuous_snd.smul continuous_fst))) continuous_const).measurableSet
  have he : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, f (a+t • x) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t => f (a+t • x) ≠ 0) hs).mp
      (ae_of_all _ (line_ae_ne h ha))
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  obtain ⟨t,ht,hn⟩ := (he.and hz).exists
  have hm := (μ.quasiMeasurePreserving_smul (inv_ne_zero hn)).comp
    (quasiMeasurePreserving_add_left μ (-a))
  filter_upwards [hm.ae ht] with x hx
  simpa only [Function.comp_apply,smul_inv_smul₀ hn,add_neg_cancel_left] using hx

end
end StructureCompetition.PencilSelection
