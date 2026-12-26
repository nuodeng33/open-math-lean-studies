import RankCompetition.TR05.Criterion
import RankCompetition.TR05.Blowup
import NLA.Proofs.TR06.ModelTangent
import NLA.Proofs.TR06.ModelSemantics

/-! Differentiating the actual CP summands witnesses the inequality
in the analytic criterion, with an explicit reciprocal amplitude. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
open NLA.Proofs.TR06.Model
variable {p : Entry n} {a b : Fin r}

def data (a b k : Fin r) (x : Space p r) : NLA.TR06.PivotData p :=
  (twist a b x (time p k), fun j => twist a b x ⟨k,some j⟩)

def term (a b k : Fin r) (x : Space p r) : Tensor n ℝ :=
  summands (anchors p r) (twist a b x) k

theorem term_pivot (a b k : Fin r) (x : Space p r) :
    term a b k x p = twist a b x (time p k) :=
  summands_pivot (anchors p r) _ _

theorem term_decomposition (hd : 0 < d) (hab : a ≠ b) {x : Space p r}
    (ht : x (time p a) ≠ 0) (hn : ∀ k, twist a b x (time p k) ≠ 0) :
    Decomposition (total a b x) (fun k => term a b k x) := by
  rw [total_eq hab ht]
  exact (decomposes_iff _ _).mpr (decomposes_decoded hd _ _ hn)

theorem term_differential (hd : 0 < d) {x : Space p r}
    (ht : x (time p a) ≠ 0) (b k : Fin r) :
    HasFDerivAt (term a b k) (fderiv ℝ (term a b k) x) x ∧
    ∀ z, RankOneTangent (term a b k x) (fderiv ℝ (term a b k) x z) := by
  have hf : DifferentiableAt ℝ (data a b k) x := by
    have h (i : Key p r) : DifferentiableAt ℝ (fun y => twist a b y i) x :=
      (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 (twist a b x) i).differentiableAt.comp x (dtwist ht)
    exact (h _).prodMk (differentiableAt_pi.mpr fun _ => h _)
  have hc := ((NLA.TR06.contDiff_tensorFromPivotData p 1).differentiable one_ne_zero
    (data a b k x)).hasFDerivAt.comp x hf.hasFDerivAt
  have he : term (p:=p) a b k = NLA.TR06.tensorFromPivotData p ∘ data a b k := rfl
  rw [he,hc.fderiv]
  exact ⟨hc,fun z => rankOneTangent_decoder p ⟨0,hd⟩ _ _⟩

theorem time_derivative (hd : 0 < d) {x : Space p r} (ht : x (time p a) ≠ 0)
    (b : Fin r) (z : Space p r) :
    z (time p a) = -(x (time p a) ^ 2) * (fderiv ℝ (term a b a) x z) p := by
  have h₁ := (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 (term a b a x) p).comp x
    (term_differential hd ht b a).1
  have h₂ := (hasDerivAt_inv ht).comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 x (time p a))
  have he : (fun y : Space p r => term a b a y p) =
      (fun t : ℝ => t⁻¹) ∘ (fun y : Space p r => y (time p a)) := by
    funext y
    rw [term_pivot,time_twist];rfl
  have he' := h₁.unique (h₂.congr_of_eventuallyEq (EventuallyEq.of_eq he))
  have hv := congrArg (fun L : Space p r →L[ℝ] ℝ => L z) he'
  change (fderiv ℝ (term a b a) x z) p = -(x (time p a)^2)⁻¹ * z (time p a) at hv
  rw [hv]
  field_simp

theorem detectable (hd : 0 < d) (hab : a ≠ b) {x : Space p r}
    (ht : x (time p a) ≠ 0) (hn : ∀ k, twist a b x (time p k) ≠ 0) :
    Detects (total a b x) r (fderiv ℝ (total a b) x) (axis (time p a)) (x (time p a)) := by
  intro z
  let v := fun k => fderiv ℝ (term a b k) x z
  refine ⟨_,v,term_decomposition hd hab ht hn,
    fun i => (term_differential hd ht b i).2 z,?_,?_⟩
  · have he : total a b =ᶠ[𝓝 x] fun y => ∑ k, term a b k y := by
      filter_upwards [(PiLp.continuous_apply 2 _ (time p a)).continuousAt.eventually_ne ht] with y hy
      exact total_eq hab hy
    have h := HasFDerivAt.fun_sum (u:=Finset.univ) (A:=fun k => term a b k)
      (A':=fun k => fderiv ℝ (term a b k) x) (fun k _ => (term_differential hd ht b k).1)
    rw [(h.congr_of_eventuallyEq he).fderiv]
    simp only [v,sum_apply]
  · change ‖z (time p a)‖ ≤ _
    rw [time_derivative hd ht b z,norm_mul,norm_neg,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hv : ‖(fderiv ℝ (term a b a) x z) p‖ ≤ ‖variation v‖ :=
      PiLp.norm_apply_le (variation v) (a,p)
    calc
      _ ≤ (x (time p a))^2 * ‖variation v‖ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (x (time p a))) (norm_nonneg (variation v))]

end Pair
end RankCompetition.TR05
