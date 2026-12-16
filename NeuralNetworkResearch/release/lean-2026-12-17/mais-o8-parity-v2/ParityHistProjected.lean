import ParityHistAlive
/-! The original finite volume estimates hold for arbitrary Borel tests
with fixed constants. The ideal sequence may be nested in age; in
particular the comparison for n−J uses its own wider terminal band. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

variable {f : Base → ℝ}

theorem compare_test (W : Patch D P T r) (h : errRad W ≤ 1/2)
    (hu : MeasurableSet U) (hs : U ⊆ T) (hm : Measurable f)
    (hf : follows D P r U n f) :
    projected f (every D P U r n) ≤ projected Prod.fst (survive D P U n) +
      ENNReal.ofReal (errorConst W*r) • volume.restrict T ∧
    projected Prod.fst (survive D P U n) ≤ projected f (every D P U r n) +
      ENNReal.ofReal (errorConst W*r) • volume.restrict T := by
  have claim (V : Set ℝ) (mv : MeasurableSet V) :=
    finite_absolute (W.narrow (mv.inter hu) (Set.inter_subset_right.trans hs)) h n
  have big (V : Set ℝ) : volume (V ∩ U) ≤ (volume : Measure ℝ) (V ∩ T) :=
    measure_mono (Set.inter_subset_inter_right V hs)
  constructor <;> apply Measure.le_iff.mpr <;> intro V mv <;>
    rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply mv,
      projected_every hm hf mv,projected_ideal _ _ _ _ mv]
  · exact (claim V mv).1.trans (add_le_add le_rfl (mul_le_mul_left' (big V) _))
  · exact (claim V mv).2.trans (add_le_add le_rfl (mul_le_mul_left' (big V) _))

def rareFactor (W : Patch D P T r) (J : ℕ) : ℝ≥0 :=
  (2 * Fintype.card (Fin J → ι) * ENNReal.ofReal (W.b^J) : ℝ≥0∞).toNNReal

theorem rareFactor_eq (W : Patch D P T r) (J : ℕ) :
    (rareFactor W J : ℝ≥0∞) =
      2 * Fintype.card (Fin J → ι) * ENNReal.ofReal (W.b^J) := by
  rw [rareFactor,ENNReal.coe_toNNReal]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ENNReal.ofReal_ne_top

theorem rare_test (W : Patch D P T r) (h : errRad W ≤ 1/2)
    {V : Set ℝ} (hu : MeasurableSet U) (hs : U ⊆ T) (ht : U ⊆ V)
    (hm : Measurable f) (hf : follows D P r U n f) (J : ℕ) (hj : J ≤ n) :
    projected f (every D P U r n) ≤
      (rareFactor W J : ℝ≥0∞) • projected Prod.fst (survive D P V (n-J)) +
      ENNReal.ofReal ((errorConst W*r)*W.γ^J) • volume.restrict T := by
  apply Measure.le_iff.mpr
  intro X mx
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.restrict_apply mx,projected_every hm hf mx,projected_ideal _ _ _ _ mx,rareFactor_eq]
  have hq := finite_rare (W.narrow (mx.inter hu) (Set.inter_subset_right.trans hs)) h n J hj
  exact hq.trans (add_le_add
    (mul_le_mul_left' (measure_mono (survive_mono D P (Set.inter_subset_inter_right X ht) _)) _)
    (mul_le_mul_left' (measure_mono (Set.inter_subset_inter_right X hs)) _))

#print axioms compare_test
#print axioms rare_test

end MAIS.CoinLine.Parity.History

