import SixSmallMoment
open MeasureTheory Set
open scoped ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000

theorem smallCDF_tail_exact {t x : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hx : 0≤x) (hx1 : x≤1) :
    1-sixCDF t x = ENNReal.ofReal (1-t^11*x^179) := by
  unfold sixCDF
  rw [sixRadiusCDF_actual_small ht ht1 hx hx1]
  have hprod : 0≤t^11*x^179:=mul_nonneg (pow_nonneg ht.le _) (pow_nonneg hx _)
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ hprod]

theorem small_layercake_piece {t a : ℝ} (ht : 0<t) (ht1 : t≤1) (ha : 0≤a) (ha1 : a≤1) :
    ENNReal.ofReal 3 * ∫⁻ x in Ioc (0:ℝ) 1,
       (1-sixCDF t (max a x))*ENNReal.ofReal (x^2) =
    ENNReal.ofReal (1-(3/182)*t^11-(179/182)*t^11*a^182) := by
  have hs : Ioc (0:ℝ) 1 = Ioc 0 a ∪ Ioc a 1 := by
    ext x
    simp only [mem_Ioc,mem_union]
    constructor
    · intro hx
      by_cases h : x≤a
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hx.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ha1⟩
      · exact ⟨lt_of_le_of_lt ha h.1,h.2⟩
  have hdis : Disjoint (Ioc (0:ℝ) a) (Ioc a 1) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  rw [hs,lintegral_union measurableSet_Ioc hdis,truncated_lower_piece t a ha,
    smallCDF_tail_exact ht ht1 ha ha1]
  have hmid : (∫⁻ x in Ioc a (1:ℝ), (1-sixCDF t (max a x))*ENNReal.ofReal (x^2)) =
    ENNReal.ofReal (∫ x in a..(1:ℝ), x^2*(1-t^11*x^179)) := by
    have he : ∀ᵐ x ∂volume.restrict (Ioc a 1), (1-sixCDF t (max a x))*ENNReal.ofReal (x^2)=
      ENNReal.ofReal (x^2*(1-t^11*x^179)) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
      rw [max_eq_right hx.1.le,smallCDF_tail_exact ht ht1 (ha.trans hx.1.le) hx.2,
        mul_comm,←ENNReal.ofReal_mul (sq_nonneg _)]
    have hi : IntervalIntegrable (fun x:ℝ=>x^2*(1-t^11*x^179)) volume a 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hn : ∀ᵐ x ∂volume.restrict (Ioc a 1), 0≤x^2*(1-t^11*x^179) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
      apply mul_nonneg (sq_nonneg _)
      exact sub_nonneg.mpr ((mul_le_mul (pow_le_one₀ ht.le ht1) (pow_le_one₀ (ha.trans hx.1.le) hx.2)
        (pow_nonneg (ha.trans hx.1.le) _) zero_le_one).trans_eq (one_mul _))
    rw [lintegral_congr_ae he,←ofReal_integral_eq_lintegral_ofReal hi.1 hn,
      ←intervalIntegral.integral_of_le ha1]
  rw [hmid]
  have hnon : 0≤1-t^11*a^179 := sub_nonneg.mpr
    ((mul_le_mul (pow_le_one₀ ht.le ht1) (pow_le_one₀ ha ha1) (pow_nonneg ha _) zero_le_one).trans_eq (one_mul _))
  have hin : 0≤∫ x in a..(1:ℝ),x^2*(1-t^11*x^179) := by
    apply intervalIntegral.integral_nonneg ha1
    intro x hx
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      ((mul_le_mul (pow_le_one₀ ht.le ht1) (pow_le_one₀ (ha.trans hx.1) hx.2)
          (pow_nonneg (ha.trans hx.1) _) zero_le_one).trans_eq (one_mul _)))
  rw [←ENNReal.ofReal_mul hnon, mul_comm (1-t^11*a^179),←ENNReal.ofReal_add
    (mul_nonneg (div_nonneg (pow_nonneg ha _) (by norm_num)) hnon) hin,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),smallMoment t a]

#print axioms small_layercake_piece
end
end ChapterSixVolume
