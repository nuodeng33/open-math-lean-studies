import ParitySkip

/-! Exact projected zero-readout velocity for each tied mask. All channel
    sums are computed with the true, nonuniform training probabilities. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Finset

def pattern (m : Choice) : Finset Site :=
  univ.filter fun i => 0 < H i ∨ (H i = 0 ∧ m (c i) (p i) = true)

theorem pattern_iff {m : Choice} {i : Site} :
    i ∈ pattern m ↔ 0 < H i ∨ (H i = 0 ∧ m (c i) (p i) = true) := by
  simp only [pattern,mem_filter,mem_univ,true_and]

attribute [local irreducible] pattern

def baseSum (m : Choice) (e : Site → ℝ) :=
  ∑ i ∈ pattern m, weight eps i * label i * e i / 2

theorem subtract_omitted (m : Choice) (f : Axis) :
    ∑ i : Site, weight eps i * (omission m f i : ℝ) =
    eps / 827^2 * (Length827Bridge.skipped f m 68 : ℝ) := by
  rw [← omitted_sum,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : H i=0
  · rw [base_weight,if_neg (tie_index h).2.2.2]
    ring
  · simp [omission,h]

theorem halfsum (m : Choice) (f : Axis) (e : Site → ℝ)
    (hh : ∀ i : Site, (Length827Grid.term f (c i) (labelZ i) (p i) : ℝ) = label i * e i) :
    24/eps * baseSum m e =
      12/(308947*827^2) * ((Length827Grid.weighted f:ℝ) -
        308947*(Length827Bridge.skipped f m 68 : ℝ)) := by
  have hx (i : Site) :
      (if i ∈ pattern m then weight eps i * label i * e i / 2 else 0) =
       (weight eps i * (cell f i:ℝ) - weight eps i * (omission m f i:ℝ))/2 := by
    rw [omission]
    rcases lt_trichotomy (H i) 0 with h|h|h
    · have hn : i ∉ pattern m := mt pattern_iff.mp (by omega)
      simp only [if_neg hn,if_neg h.ne,cell,if_neg h.not_ge,Int.cast_zero,mul_zero,sub_zero,zero_div]
    · rw [if_pos h,cell,if_pos h.ge,hh]
      cases hm : m (c i) (p i) with
      | true =>
        have hl : i ∈ pattern m := pattern_iff.mpr (.inr ⟨h,hm⟩)
        rw [if_pos hl];simp;ring
      | false =>
        have hl : i ∉ pattern m := mt pattern_iff.mp (by rw [hm]; simp [h])
        rw [if_neg hl];simp [hh]
    · have hl : i ∈ pattern m := pattern_iff.mpr (.inl h)
      rw [if_pos hl,if_neg h.ne',cell,if_pos h.le,hh,Int.cast_zero]
      ring
  have h1 :
      baseSum m e =
        ((∑ i : Site, weight eps i * (cell f i:ℝ)) -
          (∑ i : Site, weight eps i * (omission m f i:ℝ)))/2 := by
    rw [←sum_sub_distrib,Finset.sum_div]
    simp_rw [←hx]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [h1,integral,subtract_omitted]
  have hp := input.2.2.1
  field_simp
  <;> ring

def drift (m : Choice) : Plane.W :=
  (24/eps * baseSum m (fun i => p i),24/eps * baseSum m (fun i => c i))

theorem first_coord (m : Choice) :
    (drift m).1 = 12/(308947*827^2) * ((Length827Grid.weighted .price:ℝ) -
        308947*(Length827Bridge.skipped .price m 68 : ℝ)) := by
  exact halfsum m .price (fun i => p i) (fun i => by simp [Length827Grid.term,label_eq])

theorem second_coord (m : Choice) :
    (drift m).2 = 12/(308947*827^2) * ((Length827Grid.weighted .coin:ℝ) -
        308947*(Length827Bridge.skipped .coin m 68 : ℝ)) := by
  exact halfsum m .coin (fun i => c i) (fun i => by simp [Length827Grid.term,label_eq])

end MAIS.CoinLine.Parity.Original
