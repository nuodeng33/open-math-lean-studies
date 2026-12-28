module

public import StableProfiles.Top

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

variable (p q : Row)

lemma rim_int : Integrable p.rim := band_integrable ..
lemma rim_area : (∫ t, p.rim t) = p.h/32 := by
  rw [rim,band_area (sub_le_self _ (div_nonneg p.height (by norm_num))),sub_sub_cancel]

lemma rim_bounds (t : ℝ) : 0 ≤ p.rim t ∧ p.rim t ≤ 1 := band_bounds ..

lemma rim_late {t : ℝ} (ht : p.y < t) : p.rim t = 0 := band_zero (.inr ht)

lemma rim_early {t : ℝ} (ht : t ≤ p.y-p.h/32) : p.rim t = 0 := band_zero (.inl ht)

lemma rim_le (t : ℝ) : p.rim t ≤ p.ρ t := by
  rcases lt_or_ge p.y t with ht|ht
  · rw [p.rim_late ht,p.middle,strip_late _ ht]
  rcases le_or_gt t (p.y-p.h/32) with he|he
  · rw [p.rim_early he]
    exact (p.bounds t).1
  rw [p.middle,strip_one p.range.2 (by linarith only [he,p.height,p.spread_le]) ht]
  exact (p.rim_bounds _).2

lemma rim_pair : Integrable (fun t => p.rim t * q.rim t) := by
  apply q.rim_int.bdd_mul (c := 1) p.rim_int.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (p.rim_bounds t).1]
    exact (p.rim_bounds t).2

lemma G_nonneg : 0 ≤ p.G q :=
  integral_nonneg fun t => mul_nonneg (p.rim_bounds t).1 (q.rim_bounds t).1

lemma G_le : p.G q ≤ q.h/32 := by
  apply le_trans _ q.rim_area.le
  exact integral_mono (p.rim_pair q) q.rim_int (fun t =>
    mul_le_of_le_one_left (q.rim_bounds t).1 (p.rim_bounds t).2)

lemma G_flip : p.G q = q.G p :=
  integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm (p.rim t) (q.rim t))

lemma G_disjoint (small : q.y ≤ p.y-p.h/32) : p.G q = 0 := by
  have eq : (fun t => p.rim t * q.rim t) = fun t => (0:ℝ) := by
    funext t
    rcases le_or_gt t q.y with ht|ht
    · rw [p.rim_early (ht.trans small),zero_mul]
    rw [q.rim_late ht,mul_zero]
  rw [G,overlap,eq,integral_zero]

lemma G_low (le : q.z ≤ p.a) : p.G q = 0 := by
  apply p.G_disjoint q
  linarith only [p.left q le,p.height,p.spread_le]

lemma G_close (act : 0 < p.G q) : q.y-p.y < q.h/32 := by
  by_contra! far
  rw [p.G_flip,q.G_disjoint p (by linarith only [far])] at act
  exact lt_irrefl _ act

end Row

end
end MultiplicationBudget.StableProfiles
