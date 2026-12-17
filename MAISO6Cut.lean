module

public import MAISO6Power

@[expose] public section

/-! Exact strict lower cuts of the local power. This also gives the
closed-sublevel characterization used by the Cslib-frontier statement. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Topology Set Real
open scoped ENNReal
variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
  (μ : Measure (Params J p)) [hμ : μ.IsAddHaarMeasure] {x : Params J p}

theorem localPowers_nonempty (x : Params J p) : (localPowers μ x).Nonempty := by
  refine ⟨0,1,one_pos,(μ (ball x 1)).toReal+1,by positivity,?_⟩
  refine Eventually.of_forall fun ε => ?_
  rw [Real.rpow_zero,mul_one]
  have hi : sublevel (ball x 1) ε ⊆ ball x 1 := fun _ h => h.1
  exact (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hi)).trans
    (le_add_of_nonneg_right one_pos.le)

theorem learningCoefficient_cut (hx : output x = target) {a : ℝ} :
    a < learningCoefficient μ x ↔
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, a < b ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      μ (ball x r ∩ {w | loss w ≤ ε}) < ENNReal.ofReal (ε^b) := by
  constructor
  · intro h
    have hh : ∃ d ∈ localPowers μ x, a < d := by
      by_contra! hh
      exact h.not_ge (csSup_le (localPowers_nonempty μ x) hh)
    obtain ⟨d,⟨r,hr,C,_,hv⟩,had⟩ := hh
    obtain ⟨b,hab,hbd⟩ := exists_between had
    refine ⟨r,hr,b,hab,?_⟩
    have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), C * 2^d * ε^(d-b) < 1 := by
      have hs := sub_pos.mpr hbd
      have hc : Continuous (fun t : ℝ => C * 2^d * t^(d-b)) :=
        continuous_const.mul (Real.continuous_rpow_const hs.le)
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp [Real.zero_rpow hs.ne']))
    have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc : Continuous (fun t : ℝ => 2*t) := by fun_prop
        simpa using (hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      · filter_upwards [eventually_mem_nhdsWithin] with ε he
        exact mul_pos (two_pos : (0:ℝ)<2) (show 0 < ε from he)
    filter_upwards [hsmall,ht.eventually hv,eventually_mem_nhdsWithin] with ε hm hv' he
    have he' : 0 < ε := he
    have hi : ball x r ∩ {w | loss w ≤ ε} ⊆ sublevel (ball x r) (2*ε) := by
      rintro y ⟨hy,hg⟩
      exact ⟨hy,(show loss y ≤ ε from hg).trans_lt (by linarith)⟩
    have hf : μ (sublevel (ball x r) (2*ε)) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono (show sublevel (ball x r) (2*ε) ⊆ ball x r from fun _ h => h.1))
    apply (measure_mono hi).trans_lt
    rw [← ENNReal.ofReal_toReal hf, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos he' _)]
    apply hv'.trans_lt
    rw [Real.mul_rpow (by norm_num) he'.le,←mul_assoc]
    rw [Real.rpow_sub he',←mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos he' _),one_mul] at hm
    exact hm
  · rintro ⟨r,hr,b,hab,hv⟩
    refine hab.trans_le (le_csSup (exact_powers_bounded μ hx) ?_)
    refine ⟨r,hr,1,one_pos,?_⟩
    filter_upwards [hv,eventually_mem_nhdsWithin] with ε he hε
    have hi : sublevel (ball x r) ε ⊆ ball x r ∩ {w | loss w ≤ ε} :=
      fun _ hw => ⟨hw.1,hw.2.le⟩
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hi).trans he.le)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (show 0 < ε from hε).le _)] at hb
    rwa [one_mul]

#print axioms learningCoefficient_cut
end
end MAIS.O6
