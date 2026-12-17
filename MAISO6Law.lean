module

public import MAISO6Power

@[expose] public section

/-! Exact threshold and compatibility with ordinary logarithmic factors.
Multiplicity m+1 means a logarithmic factor of degree m. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Topology Set Real
open scoped ENNReal
variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
  (μ : Measure (Params J p)) [hμ : μ.IsAddHaarMeasure] {x : Params J p}

def powerLog (x : Params J p) (a : ℝ) (m : ℕ) :=
  ∃ U ∈ 𝓝 x, ∀ V ∈ 𝓝 x, V ⊆ U → ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      l * ε^a * |log ε|^m ≤ (μ (sublevel V ε)).toReal ∧
      (μ (sublevel V ε)).toReal ≤ u * ε^a * |log ε|^m

omit [μ.IsAddHaarMeasure] in
theorem powerLog_zero {a : ℝ} : powerLog μ x a 0 ↔ unitMultiplicity μ x a := by
  simp [powerLog,unitMultiplicity]

omit [μ.IsAddHaarMeasure] in
theorem powerLog_below {a b : ℝ} {m : ℕ} (h : powerLog μ x a m)
    (hb : b < a) : b ∈ localPowers μ x := by
  obtain ⟨U,hU,hh⟩ := h
  obtain ⟨R,hR,hb'⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨l,u,_,hu,hv⟩ := hh _ (ball_mem_nhds _ hR) hb'
  refine ⟨R,hR,u,hu,?_⟩
  have hg := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m:ℝ) (sub_neg.mpr hb)).def one_pos
  filter_upwards [hg,hv,eventually_mem_nhdsWithin] with ε hε h₁ he
  have he' : 0 < ε := he
  simp only [Real.rpow_natCast,one_mul,Real.norm_eq_abs,abs_of_nonneg
    (pow_nonneg (abs_nonneg (log ε)) m),abs_of_pos (Real.rpow_pos_of_pos he' _)] at hε
  refine h₁.2.trans ?_
  calc
    _ ≤ u * ε^a * ε^(b-a) := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add he',show a+(b-a) = b by ring]

theorem powerLog_upper {a b : ℝ} {m : ℕ} (h : powerLog μ x a m)
    (hb : b ∈ localPowers μ x) : b ≤ a := by
  obtain ⟨U,hU,hh⟩ := h
  obtain ⟨R,hR,hb',C,_,hf⟩ := shrink_power μ hb hU
  obtain ⟨l,u,hl,_,hv⟩ := hh _ (ball_mem_nhds _ hR) hb'
  apply compare_power hl
  filter_upwards [hv,hf,tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1)),
    eventually_mem_nhdsWithin] with ε hg hu hs he
  have he' : 0 < ε := he
  have hlog : 1 ≤ |log ε| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)) (hg.1.trans hu)

theorem coefficient_of_powerLog {a : ℝ} {m : ℕ} (h : powerLog μ x a m) :
    learningCoefficient μ x = a := by
  have hbound : ∀ b ∈ localPowers μ x, b ≤ a := fun _ hb => powerLog_upper μ h hb
  have hne : (localPowers μ x).Nonempty :=
    ⟨a-1,powerLog_below μ h (by linarith)⟩
  refine le_antisymm (csSup_le hne hbound) ?_
  by_contra! ht
  obtain ⟨b,hb,hba⟩ := exists_between ht
  exact hb.not_ge (le_csSup ⟨a,hbound⟩ (powerLog_below μ h hba))

theorem all_fits_lower (hH : p^3 ≤ Fintype.card J) (hx : output x = target) :
    (p:ℝ)^3/2 ≤ learningCoefficient μ x := by
  let a := (p:ℝ)^3/2
  have hp : 0 < a := by unfold a;have := NeZero.pos p;positivity
  by_contra! ht
  have hk : max 0 (learningCoefficient μ x / a) < 1 :=
    max_lt zero_lt_one ((div_lt_one hp).mpr ht)
  obtain ⟨α,ha,ha'⟩ := exists_between hk
  obtain ⟨R,hR,C,hC,hf⟩ := all_fits_volume μ hH hx (max_lt_iff.mp ha).1 ha'
  have hh : a*α ∈ localPowers μ x := by
    refine ⟨R,hR,C,hC,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with ε he
    exact hf ε he
  have hg : learningCoefficient μ x < α*a := (div_lt_iff₀ hp).mp (max_lt_iff.mp ha).2
  rw [mul_comm] at hg
  exact hg.not_ge (le_csSup (exact_powers_bounded μ hx) hh)

#print axioms coefficient_of_powerLog
#print axioms all_fits_lower
end
end MAIS.O6
