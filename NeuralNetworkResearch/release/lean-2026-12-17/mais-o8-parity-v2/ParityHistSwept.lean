import ParityHistWatch
/-! Linear area control for the union over both true half-step tests.
The strip lives at the shadow transverse coordinate. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
variable {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
  {mask : ι → Choice} {D : Dynamics ι}


open scoped Classical

variable {C κ X : ℝ} {K : Check ι → ℝ}

def swept (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (mask : ι → Choice)
    (X W : ℝ) (K : Check ι → ℝ) (t : ℝ) : Set Plane :=
  ⋃ j : Check ι, guardRectangle (guardA b j.2.1) (guardB b j.2.1)
    (offset η b mask j) (K j * (|W| * t)) X

variable [Fintype ι]

theorem swept_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (mask : ι → Choice)
    (X W : ℝ) (K : Check ι → ℝ) (t : ℝ) :
    MeasurableSet (swept η b mask X W K t) :=
  MeasurableSet.iUnion fun j => guardRectangle_m ..

theorem swept_bound (η : ℝ) (hb : b 0 = unitAxis) (mask : ι → Choice)
    (hX : 0 ≤ X) (W : ℝ) (hK : ∀ j, 0 ≤ K j) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ t : ℝ, 0 ≤ t →
      volume (swept η b mask X W K t) ≤ ENNReal.ofReal (F*t) := by
  let cost (j : Check ι) := 2*X*(2*(K j*|W|) / max |guardA b j.2.1| |guardB b j.2.1|)
  have hF (j : Check ι) : 0 ≤ cost j := by
    unfold cost
    have := hK j
    positivity
  refine ⟨∑ j, cost j,sum_nonneg (fun j _ => hF j),?_⟩
  intro t ht
  unfold swept
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (hF j) ht)]
  apply Finset.sum_le_sum
  intro j _
  apply (actual_guard_strips hb j.2.1.property _ _ _ (mul_nonneg (hK j)
    (mul_nonneg (abs_nonneg _) ht))).trans
  rw [←ENNReal.ofReal_mul (show 0 ≤ 2*X by positivity)]
  apply le_of_eq
  congr 1
  unfold cost
  ring

theorem swept_contains (hX : D.box = closedBall (0:Plane) X) (hK : ∀ j, 0 ≤ K j)
    (hk : ∀ j, ∀ x ∈ slab D, ∀ z ∈ slab D,
       |watch η b mask j x - watch η b mask j z| ≤ K j * dist x z) :
    GuardsClose D (physicalGuards η b mask) C κ (swept η b mask X (widthConst D C κ) K) := by
  intro a x z t hx hz hz' ht hd
  by_cases h : ∀ j : Check ι, 0 < watch η b mask j x ↔ 0 < watch η b mask j z
  · exact Or.inl (watch_sign h a)
  right
  obtain ⟨j,hj⟩ := not_forall.mp h
  apply Set.mem_iUnion.mpr
  refine ⟨j,?_⟩
  have hbox := hz.2.2
  rw [hX, Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff] at hbox
  refine ⟨abs_le.mp hbox.1,abs_le.mp hbox.2,?_⟩
  rw [←watch_zero η b mask j z hz']
  apply le_trans _ ((hk j x hx z hz).trans (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1)) (hK j)))
  by_cases hx' : 0 < watch η b mask j x
  · have hz₀ := le_of_not_gt (fun hz₀ => hj (iff_of_true hx' hz₀))
    rw [abs_of_nonpos hz₀,abs_of_nonneg (sub_nonneg.mpr (hz₀.trans hx'.le))]
    linarith
  · have hz₀ : 0 < watch η b mask j z := by
      by_contra h₀
      exact hj (iff_of_false hx' h₀)
    rw [abs_of_nonneg hz₀.le,abs_of_nonpos (sub_nonpos.mpr ((le_of_not_gt hx').trans hz₀.le))]
    linarith

#print axioms swept_bound
#print axioms swept_contains

end MAIS.CoinLine.ParityChart
