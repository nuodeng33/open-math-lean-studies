module

public import CostTransport.Density

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable (P : Sample) {i : ℕ} {t v : ℝ}

lemma sheet_mem (hi : i ∈ P.s) (h : 0 < density P i (t,v)) :
    0 < P.field t ∧ v ∈ Set.Ioc (0:ℝ) 2 ∧
    2*past P i t ≤ v*P.field t ∧ v*P.field t ≤ 2*past P i t+2 := by
  have hp : 0 < P.field t := by
    by_contra! bad
    have z := le_antisymm bad (P.field_pos t)
    simp [density,z] at h
  have ho : v ∈ Set.Ioc (0:ℝ) 2 := by
    by_contra bad
    have bound := h.trans_le (density_le P hi t v)
    rw [band,Set.indicator_of_notMem bad,mul_zero] at bound
    exact lt_irrefl _ bound
  have mem : v ∈ Set.Ioc (start P i t) (stop P i t) := by
    by_contra bad
    simp [density,band,bad] at h
  obtain ⟨low,high⟩ := mem
  rw [start_eq,div_lt_iff₀ hp] at low
  rw [stop,start_eq,share,←add_div,le_div_iff₀ hp] at high
  exact ⟨hp,ho,low.le,by linarith only [high,((P.g i).bounds t).2]⟩

lemma local_distance {b K c p w : ℝ} (hk : 0 < K) (hb : |b-K| ≤ w)
    (hv : v ∈ Set.Ioc (0:ℝ) 2) (lo : 2*p ≤ v*b) (hi : v*b ≤ 2*p+2) :
    K*|v-c/K| ≤ |2*p-c|+2+2*w := by
  have bd : |v*(b-K)| ≤ 2*w := by
    rw [abs_mul,abs_of_pos hv.1]
    exact mul_le_mul hv.2 hb (abs_nonneg _) (by norm_num)
  rw [←abs_of_pos hk,←abs_mul]
  rw [abs_of_pos hk]
  rw [mul_sub,mul_div_cancel₀ _ hk.ne']
  have a := abs_le.mp (le_refl |2*p-c|)
  exact abs_le.mpr ⟨by linarith only [a,lo,abs_le.mp bd],by linarith only [a,hi,abs_le.mp bd]⟩

def bill (P : Sample) (K : ℝ) (i : ℕ) (p : ℝ × ℝ) :=
  density P i p * |p.2-P.c i/K|

lemma bill_nonneg (K : ℝ) (i : ℕ) (p : ℝ × ℝ) : 0 ≤ bill P K i p :=
  mul_nonneg (density_nonneg ..) (abs_nonneg _)

lemma bill_bound (hi : i ∈ P.s) (K : ℝ) (p : ℝ × ℝ) :
    bill P K i p ≤ density P i p * (2+|P.c i/K|) := by
  obtain ⟨t,v⟩ := p
  rw [bill]
  rcases (density_nonneg P i (t,v)).eq_or_lt with z|pos
  · rw [←z,zero_mul,zero_mul]
  have hv := (sheet_mem P hi pos).2.1
  apply mul_le_mul_of_nonneg_left _ pos.le
  exact (abs_sub ..).trans (add_le_add_left
    (by rw [abs_of_pos hv.1];exact hv.2) _)

lemma bill_int (hi : i ∈ P.s) (K : ℝ) : Integrable (bill P K i) plane := by
  apply ((density_int P hi).mul_const (2+|P.c i/K|)).mono'
  · unfold bill
    apply Measurable.aestronglyMeasurable
    apply (density_measurable P i).mul
    simp_rw [←Real.norm_eq_abs]
    exact (measurable_snd.sub measurable_const).norm
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bill_nonneg ..)]
    exact bill_bound P hi K p

end
end MultiplicationBudget.CostTransport
