module
public import StructureCompetition.Angular.LpBox

/-! Lp products: exact reduction to a binary weighted-loss decision problem.
The comparison is uniform in the menu, not restricted to a single cone. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set
open scoped ENNReal
noncomputable section

def disagreement {s : ℕ} (w : Fin s → ℝ) (σ τ : Fin s → Bool) : ℝ :=
  ∑ i, if σ i = τ i then 0 else w i

variable {E : Type*} [TopologicalSpace E] {f : E → ℂ}
namespace BinaryOutputs
variable (h : BinaryOutputs f)
abbrev wordBox {s : ℕ} (p : ℝ≥0∞) (τ : Fin s → Bool) :=
  lpBox p (fun i => outSet f (h.component (τ i)))
private theorem occupied (b) : (outSet f (h.component b)).Nonempty :=
  ((stableComponentSet_nonempty f _).image _).closure

theorem private_mem (b) : h.privatePoint b ∈ outSet f (h.component b) := by
  obtain ⟨c,hc⟩ := h.covers (h.privatePoint b)
  cases b <;> cases c <;> first | exact hc | exact False.elim (h.separated false hc) | exact False.elim (h.separated true hc)

private theorem scale_bound {A : Set ℂ} (ha : Conical A) (hc : IsClosed A) (hn : A.Nonempty)
    {a : ℝ} (hb : ∀ u, ‖u‖=1 → Metric.infDist u A ≤ a) (x : ℂ) :
    Metric.infDist x A ≤ ‖x‖ * a := by
  by_cases hz : x=0
  · rw [hz,Metric.infDist_zero_of_mem (ha.zero hn),norm_zero,zero_mul]
  have hn₁ := norm_pos_iff.mpr hz
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by
    change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn₁.ne']
  have heq : ‖x‖ • u = x := smul_inv_smul₀ hn₁.ne' x
  calc
    _ = Metric.infDist (‖x‖ • u) A := by rw [heq]
    _ = ‖x‖ * Metric.infDist u A := ha.distance hc hn hn₁.le u
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ hu) hn₁.le

theorem sum_power_distance {s : ℕ} (p : ℝ≥0∞) [Fact (1≤p)] (hp : 0<p.toReal)
    (z : PiLp p (fun _ : Fin s => ℂ)) (τ : Fin s → Bool) :
    (Metric.infDist z (h.wordBox p τ)) ^ p.toReal =
      ∑ i, (Metric.infDist (z i) (outSet f (h.component (τ i)))) ^ p.toReal := by
  rw [wordBox, lpBox_infDist p hp _ (fun _ => isClosed_closure) (fun _ => h.occupied _)]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg Metric.infDist_nonneg _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

theorem weight_upper {s : ℕ} (p : ℝ≥0∞) [Fact (1≤p)] (hp : 0<p.toReal)
    {a : ℝ} (ha : 0 ≤ a)
    (bound : ∀ b z, ‖z‖=1 → Metric.infDist z (outSet f (h.component b)) ≤ a)
    (z : PiLp p (fun _ : Fin s => ℂ)) :
    ∃ σ : Fin s → Bool, ∀ τ, (Metric.infDist z (h.wordBox p τ)) ^ p.toReal ≤
      a ^ p.toReal * disagreement (fun i => ‖z i‖^p.toReal) σ τ := by
  classical
  choose σ hσ using fun i => h.covers (z i)
  refine ⟨σ,fun τ => ?_⟩
  rw [h.sum_power_distance p hp,disagreement,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : σ i=τ i
  · have hzi := hσ i; rw [e] at hzi
    simp [e,Metric.infDist_zero_of_mem hzi,Real.zero_rpow hp.ne']
  · rw [ite_eq_right e,mul_comm,← Real.mul_rpow (norm_nonneg _) ha]
    exact Real.rpow_le_rpow Metric.infDist_nonneg
      (scale_bound (h.scales _) isClosed_closure (h.occupied _) (bound _) _) hp.le

theorem weight_realized {s : ℕ} (p : ℝ≥0∞) [Fact (1≤p)] (hp : 0<p.toReal)
    {a : ℝ} (ha : 0 ≤ a)
    (sharp : ∀ b, Metric.infDist (h.privatePoint b) (outSet f (h.component (!b)))=a)
    (σ : Fin s → Bool) (w : Fin s → ℝ) (hw : ∀i,0≤w i) (hSum : ∑i, w i = 1) :
    ∃ z : PiLp p (fun _ : Fin s => ℂ), ‖z‖=1 ∧ ∀ τ,
      (Metric.infDist z (h.wordBox p τ)) ^ p.toReal = a ^ p.toReal * disagreement w σ τ := by
  classical
  let r (i : Fin s) := (w i)^(1/p.toReal)
  have hr i : 0≤r i := Real.rpow_nonneg (hw i) _
  have hrp i : (r i)^p.toReal=w i := by
    change ((w i)^(1/p.toReal))^p.toReal=w i
    rw [←Real.rpow_mul (hw i),one_div_mul_cancel hp.ne',Real.rpow_one]
  let z : PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p (fun i => r i • h.privatePoint (σ i))
  refine ⟨z,?_,fun τ => ?_⟩
  · rw [PiLp.norm_eq_sum hp]
    have eq i : ‖z i‖^p.toReal=w i := by
      change ‖r i • h.privatePoint (σ i)‖^p.toReal = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr i),h.unit,mul_one,hrp]
    simp_rw [eq];rw [hSum,Real.one_rpow]
  · rw [h.sum_power_distance p hp,disagreement,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Metric.infDist (r i • h.privatePoint (σ i)) _ ^ p.toReal = _
    rw [(h.scales _).distance isClosed_closure (h.occupied _) (hr i)]
    by_cases e : σ i=τ i
    · rw [←e,Metric.infDist_zero_of_mem (h.private_mem _),mul_zero,Real.zero_rpow hp.ne',ite_eq_left rfl,mul_zero]
    · have opp : τ i = !(σ i) := by cases hτ : τ i <;> cases hσ : σ i <;> simp_all
      rw [ite_eq_right e,opp,sharp,Real.mul_rpow (hr i) ha,hrp,mul_comm]

#print axioms weight_realized
#print axioms weight_upper
end BinaryOutputs
end
end StructureCompetition.Angular
