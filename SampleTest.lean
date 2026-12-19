module

public import Hoeffding
public import Packing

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


theorem tail_rare (hn : 0 < N) (hg : 0 < g) (hm : Moment μ)
    (ht : (∫ y, tail B y ∂μ) ≤ η*g/64) :
    (draws μ N).real {X | g/16 ≤ avg (tail B) X} ≤ η/4 := by
  have hN : 0 < (N:ℝ) := by positivity
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun X => tail B (X i)) (draws μ N) :=
    (measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp_of_integrable
      (tail_integrable hm B)
  have h0 (X : Fin N → E) : 0 ≤ avg (tail B) X := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hN.le
    unfold tail
    split <;> positivity
  have hx : Integrable (avg (N := N) (tail B)) (draws μ N) :=
    (integrable_finsetSum _ hi).div_const _
  have he : (∫ X, avg (tail B) X ∂draws μ N) = ∫ y, tail B y ∂μ := by
    unfold avg
    rw [integral_div,integral_finsetSum _ hi]
    simp_rw [marginal_mean (tail_measurable B)]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hN.ne']
  have ha := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hx (g/16)
  rw [he] at ha
  exact le_of_mul_le_mul_left (ha.trans (by linarith)) (show 0 < g/16 by positivity)

def threshold (B g r η : ℝ) (d : ℕ) : ℝ :=
  ((8 : ℕ) : ℝ)*B^4/g^2*((d:ℝ)*Real.log (1+((2 : ℕ) : ℝ)/r) + Real.log (((8 : ℕ) : ℝ)/η))

theorem exp_small {r : ℝ} {d : ℕ} (hb : 0 < B) (hg : 0 < g) (hr : 0 < r) (he : 0 < η)
    (ht : threshold B g r η d ≤ N) :
    Real.exp (- (N:ℝ)*g^2/(8*B^4)) ≤ η/(8*(1+2/r)^d) := by
  let c := 1 + 2/r
  have hc : 0 < c := by unfold c; positivity
  unfold threshold at ht
  have hx : - (N:ℝ)*g^2/(8*B^4) ≤ - (d * Real.log c + Real.log (8/η)) := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
    change - (N:ℝ)*g^2 ≤ - (d*Real.log (1+2/r) + Real.log (8/η)) * (8*B^4)
    linarith
  refine (Real.exp_le_exp.mpr hx).trans_eq ?_
  rw [Real.exp_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log hc,Real.exp_log (by positivity)]
  change _ = η/(8*c^d)
  field_simp

theorem finite_net_test (hl : 0 < lam) (hn : 0 < N) (hb : 0 < B) (hg : 0 < g)
    (he : 0 < η) (hee : η ≤ 1) (hm : Moment μ)
    (ht : (∫ y, tail B y ∂μ) ≤ η*g/64)
    (D : Finset (Dict E m)) {d : ℕ}
    (hc : (D.card:ℝ) ≤ (1+2/radius lam B g)^d)
    (hd : ∀ U : Dict E m, ∃ W ∈ D, dist U W ≤ radius lam B g)
    (hN : threshold B g (radius lam B g) η d ≤ N) :
    ∃ S : Set (Fin N → E), MeasurableSet S ∧ 1-η ≤ (draws μ N).real S ∧
      ∀ X ∈ S, ∀ U : Dict E m, |empirical lam X U - objective lam μ U| ≤ 21*g/64 := by
  let T := {X : Fin N → E | g/16 ≤ avg (tail B) X}
  let F (U : Dict E m) :=
    {X : Fin N → E | g/8 < |avg (clipped lam B U) X - ∫ y, clipped lam B U y ∂μ|}
  have ha {f : E → ℝ} (hf : Measurable f) : Measurable (avg (N := N) f) := by
    unfold avg
    fun_prop
  have htm : MeasurableSet T := measurableSet_le measurable_const (ha (tail_measurable B))
  have hfm (U) : MeasurableSet (F U) := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((ha (clipped_meas hl B U)).sub_const _))
  have hT : (draws μ N).real T ≤ η/4 := tail_rare hn hg hm ht
  have hD : (draws μ N).real (⋃ U ∈ D, F U) ≤ η/4 := by
    refine (measureReal_biUnion_finset_le D F).trans
      ((Finset.sum_le_sum fun U _ => two_sided hl hn hb hg U).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hr := radius_pos hl hb hg
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_left (exp_small hb hg hr he hN) (by norm_num))
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
    norm_num
  refine ⟨(T ∪ ⋃ U ∈ D, F U)ᶜ,(htm.union (D.measurableSet_biUnion fun U _ => hfm U)).compl,?_,?_⟩
  · rw [measureReal_compl (htm.union (D.measurableSet_biUnion fun U _ => hfm U)),probReal_univ]
    linarith [(measureReal_union_le (μ := draws μ N) T (⋃ U ∈ D, F U)).trans (add_le_add hT hD)]
  intro X hx U
  refine uniform_of_good hl hb hg hm hn X hd (ht.trans (by nlinarith))
    (not_le.mp (show X ∉ T from fun h => hx (Or.inl h))).le ?_ U
  exact fun W hw => not_lt.mp fun h => hx (Or.inr (mem_iUnion₂.mpr ⟨W,hw,h⟩))

#print axioms finite_net_test
end Samples
end Dictionary
