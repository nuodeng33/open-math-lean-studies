module

public import MAISO6Box

@[expose] public section

/-! Physical-space volume bounds for every exact fit, including singular
ones. The constants and neighborhoods may depend on the fit and α. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Topology Set
open scoped ENNReal
variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
  {α : ℝ} {x : Params J p}

def lossSet (J : Type) [Fintype J] (p : ℕ) [NeZero p] (ε : ℝ) :=
  {w : Params J p | loss w < ε}

theorem lossSet_meas (ε : ℝ) : MeasurableSet (lossSet J p ε) := by
  have ht : Continuous (loss (J:=J) (p:=p)) := by
    unfold loss sumSquares output contribution hidden
    simp only [Pi.sub_apply]
    fun_prop
  exact (isOpen_lt ht continuous_const).measurableSet

theorem read_small [DecidableEq J] (ha : 0 < α) (ha' : α < 1) (r : Bundle J (p^2) p)
    (c : Cols (p^2) p) (w : Params J p) (ρ : ℝ) {ε : ℝ} (he : 0 < ε)
    (ν : Measure (Probe p)) [ν.IsAddHaarMeasure] :
    (∫⁻ t in ball 0 ρ, (lossSet J p ε).indicator 1 (w + pushRead r t) ∂ν) ≤
      (ν (ball 0 ρ) + ν (ball 0 1)) *
      ENNReal.ofReal ((2*(p:ℝ))^((p:ℝ)^3 * α)) *
      ENNReal.ofReal (ε^((p:ℝ)^3/2 * α)) * mass α r c w := by
  let S := (fun t => w + pushRead r t) ⁻¹' lossSet J p ε
  have hR : 0 < 2*(p:ℝ)*√ε := by have := NeZero.pos p; positivity
  have hb := box_mass ν ha ha' (readOp r c w) (aim c w) (ρ:=ρ) hR S
    (fun t ht => read_localizes r c w t he ht)
  rw [readOp_mass,probe_power he,ENNReal.ofReal_mul (by positivity),←mul_assoc] at hb
  refine le_trans (lintegral_mono ?_) hb
  intro t
  dsimp only
  by_cases ht : w + pushRead r t ∈ lossSet J p ε
  · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ S from ht)]
    rfl
  · rw [indicator_of_notMem ht]
    exact bot_le

variable (μ : Measure (Params J p)) [μ.IsAddHaarMeasure]

theorem all_fits_volume (hH : p^3 ≤ Fintype.card J) (hx : output x = target)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      (μ (sublevel (ball x R) ε)).toReal ≤ C * ε^((p:ℝ)^3/2 * α) := by
  classical
  let ν := (volume : Measure (Probe p))
  letI : ν.IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  obtain ⟨r,c,_,_,R,hR,hf⟩ := full_moment μ hH hx ha ha'
  obtain ⟨ρ,_,K,hk,hb⟩ := sliding μ ν (x:=x) hR (pushRead_cont r) (pushRead_zero r)
  let L := (ν (ball 0 ρ) + ν (ball 0 1)) * ENNReal.ofReal ((2*(p:ℝ))^((p:ℝ)^3 * α))
  have hl : L ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne,measure_ball_lt_top.ne⟩)
    ENNReal.ofReal_ne_top
  let D := K * L * ∫⁻ w in ball x R, mass α r c w ∂μ
  have hd : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hl) hf
  refine ⟨R/2,half_pos hR,D.toReal+1,by positivity,?_⟩
  intro ε he
  let z := ε^((p:ℝ)^3/2 * α)
  have hz : 0 < z := Real.rpow_pos_of_pos he _
  have hle : μ (sublevel (ball x (R/2)) ε) ≤ D * ENNReal.ofReal z := by
    have hs := hb ((lossSet J p ε).indicator 1) (measurable_const.indicator (lossSet_meas (J:=J) (p:=p) ε) :
      Measurable ((lossSet J p ε).indicator (1 : Params J p → ℝ≥0∞)))
    rw [lintegral_indicator_one (lossSet_meas ε),Measure.restrict_apply (lossSet_meas ε),inter_comm] at hs
    apply hs.trans
    calc
      _ ≤ K * ∫⁻ w in ball x R, L * ENNReal.ofReal z * mass α r c w ∂μ := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply lintegral_mono
        intro w
        exact read_small ha ha' r c w ρ he ν
      _ = _ := by
        rw [lintegral_const_mul _ (mass_meas _ _ _)]
        unfold D
        ac_rfl
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.le] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hz.le)

#print axioms all_fits_volume
end
end MAIS.O6
