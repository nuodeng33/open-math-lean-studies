import ParityHistCone
import ParityChartC2Local

/-! # The weighted graph transform used by Appendix C.7.
The longitudinal coordinate is weighted in the same max norm as smallSlope. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

def wBase (M : ℝ) (v : Base) := max (M*|v.1|) ‖v.2‖

theorem wBase_nonneg (M : ℝ) (v : Base) : 0 ≤ wBase M v :=
  (norm_nonneg v.2).trans (le_max_right _ _)

theorem wBase_zero (M : ℝ) : wBase M 0 = 0 := by simp [wBase]

theorem wBase_eq_zero {M : ℝ} (hM : 0 < M) {v : Base} (h : wBase M v = 0) : v=0 := by
  have hu : M*|v.1|≤0 := (le_max_left (M*|v.1|) ‖v.2‖).trans (le_of_eq h)
  have hv : ‖v.2‖≤0 := (le_max_right (M*|v.1|) ‖v.2‖).trans (le_of_eq h)
  exact Prod.ext (abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hu hM) (abs_nonneg _)))
    (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))

theorem wBase_add {M : ℝ} (hM : 0 ≤ M) (u v : Base) :
    wBase M (u+v) ≤ wBase M u+wBase M v := by
  unfold wBase
  apply max_le
  · rw [Prod.fst_add]
    calc
      _ ≤ M*(|u.1|+|v.1|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hM
      _ ≤ _ := by rw [mul_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem wBase_smul (M c : ℝ) (u : Base) : wBase M (c • u) = |c| * wBase M u := by
  unfold wBase
  rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,
    mul_left_comm M, mul_max_of_nonneg _ _ (abs_nonneg c)]

theorem wBase_neg (M : ℝ) (u : Base) : wBase M (-u)=wBase M u := by
  simp [wBase]

theorem wBase_sub {M : ℝ} (hM : 0 ≤ M) (u v : Base) :
    wBase M (u-v) ≤ wBase M u+wBase M v := by
  simpa only [sub_eq_add_neg,wBase_neg] using wBase_add hM u (-v)

theorem weighted_injective {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    {B : Endo} (hB : ∀ v, γ*wBase M v≤wBase M (B v)) : Function.Injective B := by
  intro u v huv
  have h : B (u-v)=0 := by rw [map_sub,huv,sub_self]
  have hw := hB (u-v)
  rw [h,wBase_zero] at hw
  exact sub_eq_zero.mp (wBase_eq_zero hM (le_antisymm
    (nonpos_of_mul_nonpos_right hw hγ) (wBase_nonneg _ _)))

theorem weighted_base_det {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    {B : Endo} (hB : ∀ v, γ*wBase M v≤wBase M (B v)) : B.det ≠ 0 := by
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    (LinearMap.ker_eq_bot.mpr (weighted_injective hM hγ hB))

theorem weighted_graph_step {M γ a e : ℝ} (hM : 0 < M) (hγ : 0 < γ) (he : 0 ≤ e)
    {P : Tangent} {A : Slope}
    (hB : ∀ v, γ*wBase M v≤wBase M (base P A v))
    (ha : ∀ v, |(P (A v,v)).1| ≤ a*wBase M v)
    (hb : a≤γ*e) :
    ∃ A', P.comp (graph A) = (graph A').comp (base P A) ∧ smallSlope M A' e := by
  let B := base P A
  have hj : Function.Injective B := weighted_injective hM hγ hB
  let J := (LinearEquiv.ofBijective B.toLinearMap
    ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  let rise : Slope := (ContinuousLinearMap.fst ℝ ℝ Base).comp (P.comp (graph A))
  let A' : Slope := rise.comp J.symm.toContinuousLinearMap
  have hJ (v : Base) : J v=B v := rfl
  have hJ' (v : Base) : B (J.symm v)=v := by rw [←hJ,ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨A',?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have heq : (P (A v,v)).2=B v := rfl
    change P (A v,v) = (A' (B v),B v)
    apply Prod.ext
    · change (P (A v,v)).1 = rise (J.symm (B v))
      rw [←hJ,ContinuousLinearEquiv.symm_apply_apply]
      rfl
    · exact heq
  · intro v
    change |(P (A (J.symm v),J.symm v)).1| ≤ e*wBase M v
    have hc := hB (J.symm v)
    change γ*wBase M (J.symm v) ≤ wBase M (B (J.symm v)) at hc
    rw [hJ'] at hc
    refine (ha (J.symm v)).trans ((mul_le_mul_of_nonneg_right hb (wBase_nonneg _ _)).trans ?_)
    rw [mul_comm γ e,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc he

theorem graph_derivative_split (P : Tangent) (A : Slope) (v : Base) :
    P (A v,v) = (A v) • P (1,0)+P (0,v) := by
  have he : ((A v,v):History.Row) = (A v) • ((1,0):History.Row)+((0,v):History.Row) := by
    simp [Prod.smul_mk]
  conv_lhs => rw [he]
  rw [map_add,map_smul]

theorem base_graph_split (P : Tangent) (A : Slope) (v : Base) :
    base P A v = (A v) • (P (1,0)).2+base P 0 v :=
  congrArg Prod.snd (graph_derivative_split P A v)

#print axioms weighted_base_det
#print axioms weighted_graph_step


end MAIS.CoinLine.ParityChart
