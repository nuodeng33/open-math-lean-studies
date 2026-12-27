import SevenWeightedDirectionGrid
import SevenTKNormalizedFubini
import SevenHighProbabilityBound
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2200000
attribute [local irreducible] actualTKCellFamilyIndicator actualDirectionCellCost

private theorem intervalGrid_lintegral (a:ℕ→ℝ) (f:ℝ→ℝ≥0∞) (N:ℕ) :
    (∫⁻ x in Ioc (a 0) (a N), f x) ≤
      ∑ i∈Finset.range N,∫⁻ x in Ioc (a i) (a (i+1)),f x := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ∫⁻ x in Ioc (a 0) (a N) ∪ Ioc (a N) (a (N+1)),f x :=
        lintegral_mono_set Ioc_subset_Ioc_union_Ioc
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ _ := add_le_add_left ih _

private theorem actualDirectionCellCost_nested (n k:ℕ) (sγ sΔ:ℝ) (z:Fin 37→ℝ) :
    actualDirectionCellCost n k sγ sΔ z =
      ∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)),ENNReal.ofReal (t^2)*
        ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z) := by
  unfold actualDirectionCellCost actualTKCellMeasure
  have hf : Measurable (fun p:ℝ×ℝ=>actualTKCellFamilyIndicator n k sγ sΔ (p,z)):=
    (actualTKCellFamilyIndicator_measurable n k sγ sΔ).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.1^2)*actualTKCellFamilyIndicator n k sγ sΔ (p,z)):=
    (measurable_fst.pow_const _).ennreal_ofReal.mul hf
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro t
  change (∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)), ENNReal.ofReal (t^2)*
    actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z)) = _
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Any real physical high chart failure dominated on the original
actual cells by the actual normalized physical prefix failure indicator
has cost bounded by the literal direction grid. The axes are harmless
because only the continuous t/k integration is performed here. -/
theorem actualDirectionGridCost_dominates (sγ sΔ:ℝ) (z:Fin 37→ℝ) (F:ℝ→ℝ→ℝ≥0∞)
    (hF:∀ n∈Finset.range 24,∀ k∈Finset.range 288,
      ∀ t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)),
      ∀ κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)),
        F t κ ≤ actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z)) :
    (∫⁻ t in Ioo (0:ℝ) (707107/1000000),ENNReal.ofReal (t^2)*
        ∫⁻ κ in Ico (0:ℝ) (1/10),F t κ) ≤ actualDirectionGridCost sγ sΔ z := by
  have ht0:sevenTGrid 0=0:=by norm_num [sevenTGrid]
  have ht1:sevenTGrid 24=(707107/1000000:ℝ):=by norm_num [sevenTGrid]
  have hk0:sevenKGrid 0=0:=by norm_num [sevenKGrid]
  have hk1:sevenKGrid 288=(1/10:ℝ):=by norm_num [sevenKGrid]
  have ht:=intervalGrid_lintegral sevenTGrid
    (fun t=>ENNReal.ofReal (t^2)*∫⁻ κ in Ico (0:ℝ) (1/10),F t κ) 24
  rw [ht0,ht1] at ht
  unfold actualDirectionGridCost
  simp_rw [actualDirectionCellCost_nested]
  rw [restrict_Ioo_eq_restrict_Ioc]
  apply ht.trans
  apply Finset.sum_le_sum
  intro n hn
  have he: (∑ k∈Finset.range 288,∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)),
      ENNReal.ofReal (t^2)*∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z)) =
    ∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)),ENNReal.ofReal (t^2)*
      ∑ k∈Finset.range 288,∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z) := by
    have hm:∀ k:ℕ,Measurable (fun t:ℝ=>ENNReal.ofReal (t^2)*
      ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z)) := by
      intro k
      have h:Measurable (fun p:ℝ×ℝ=>actualTKCellFamilyIndicator n k sγ sΔ (p,z)):=
        (actualTKCellFamilyIndicator_measurable n k sγ sΔ).comp (measurable_id.prodMk measurable_const)
      exact (measurable_id.pow_const _).ennreal_ofReal.mul h.lintegral_prod_right'
    rw [←lintegral_finsetSum _ (fun k _=>hm k)]
    apply lintegral_congr
    intro t
    rw [Finset.mul_sum]
  rw [he]
  apply setLIntegral_mono' measurableSet_Ioc
  intro t ht'
  apply mul_le_mul_right
  have hk:=intervalGrid_lintegral sevenKGrid (F t) 288
  rw [hk0,hk1] at hk
  rw [restrict_Ico_eq_restrict_Ioc]
  apply hk.trans
  apply Finset.sum_le_sum
  intro k hm
  exact setLIntegral_mono' measurableSet_Ioc (fun κ hκ=>hF n hn k hm t ht' κ hκ)

#print axioms actualDirectionGridCost_dominates
end
end ChapterSixVolume
