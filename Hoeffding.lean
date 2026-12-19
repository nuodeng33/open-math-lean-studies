module

public import Truncated
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

namespace Samples
open scoped Classical
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}

open ProbabilityTheory
open scoped NNReal
variable [IsProbabilityMeasure μ] {B g η : ℝ} 


theorem marginal_mean {f : E → ℝ} (hf : Measurable f) (i : Fin N) :
    (∫ X, f (X i) ∂draws μ N) = ∫ y, f y ∂μ := by
  have hp := measurePreserving_eval (fun _ : Fin N => μ) i
  calc
    _ = ∫ y, f y ∂(draws μ N).map (Function.eval i) :=
      (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [show (draws μ N).map (Function.eval i) = μ from hp.map_eq]

theorem one_sided (hn : 0 < N) (hb : 0 < B) (hg : 0 < g) {f : E → ℝ}
    (hf : Measurable f) {a b : ℝ} (hr : ∀ y, f y ∈ Icc a b) (he : b-a = B^2/2) :
    (draws μ N).real {X | g/8 ≤ avg f X - ∫ y, f y ∂μ} ≤
      Real.exp (- (N:ℝ)*g^2/(8*B^4)) := by
  let F (i : Fin N) (X : Fin N → E) := f (X i) - ∫ y, f y ∂μ
  let c := (‖b-a‖₊/2)^2
  have hi : iIndepFun F (draws μ N) :=
    iIndepFun_pi (μ := fun _ : Fin N => μ)
      (X := fun _ y => f y - ∫ x, f x ∂μ) (fun _ => (hf.sub_const _).aemeasurable)
  have hs (i : Fin N) (_ : i ∈ Finset.univ) : HasSubgaussianMGF (F i) c (draws μ N) := by
    have hh := hasSubgaussianMGF_of_mem_Icc (μ := draws μ N)
      (hf.comp (measurable_pi_apply i)).aemeasurable
      (Eventually.of_forall fun X => hr (X i))
    have he' : (∫ X, (f ∘ Function.eval i) X ∂draws μ N) = ∫ y, f y ∂μ :=
      marginal_mean hf i
    rw [he'] at hh
    exact hh
  have hN : 0 < (N:ℝ) := by positivity
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (c := fun _ => c)
    (s := Finset.univ) hs (show 0 ≤ (N:ℝ)*g/8 by positivity)
  refine le_trans (measureReal_mono ?_) (h.trans_eq ?_)
  · intro X hx
    change g/8 ≤ (∑ i, f (X i))/N - ∫ y, f y ∂μ at hx
    change (N:ℝ)*g/8 ≤ ∑ i, (f (X i) - ∫ y, f y ∂μ)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith [(le_div_iff₀ hN).mp (le_sub_iff_add_le.mp hx)]
  congr 1
  have hec : (c:ℝ) = B^4/16 := by
    simp [c,he,Real.norm_eq_abs]
    <;> ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,hec]
  field_simp
  <;> ring

theorem two_sided (hl : 0 < lam) (hn : 0 < N) (hb : 0 < B) (hg : 0 < g) (U : Dict E m) :
    (draws μ N).real {X | g/8 < |avg (clipped lam B U) X - ∫ y, clipped lam B U y ∂μ|} ≤
      2 * Real.exp (- (N:ℝ)*g^2/(8*B^4)) := by
  let f := clipped lam B U
  have hf := clipped_meas hl B U
  have ht := one_sided (μ := μ) hn hb hg hf (fun y => clipped_bounds hl y B U) (sub_zero _)
  have hd := one_sided (μ := μ) hn hb hg (f := fun y => -f y) hf.neg
    (a := -(B^2/2)) (b := 0) (fun y =>
      ⟨neg_le_neg (clipped_bounds hl y B U).2,neg_nonpos.mpr (clipped_bounds hl y B U).1⟩)
    (by ring)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ht hd))
  intro X hx
  change g/8 < |avg f X - ∫ y, f y ∂μ| at hx
  rcases lt_abs.mp hx with h|h
  · exact Or.inl h.le
  right
  change g/8 ≤ avg (fun y => -f y) X - ∫ y, -f y ∂μ
  have hh : avg (fun y => -f y) X = -avg f X := by
    rw [avg,avg,Finset.sum_neg_distrib,neg_div]
  rw [hh,integral_neg]
  change g/8 < -(avg f X - ∫ y, f y ∂μ) at h
  linarith

#print axioms two_sided
end Samples
end Dictionary
