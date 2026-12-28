module

public import ReverseBounds.Axis

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

def total (D : Finset ℕ) (f : ℕ → ℝ → ℝ) (t : ℝ) := ∑ j ∈ D, f j t
def power (g : ℝ → ℝ) := ∫ t, g t * g t
def area (g : ℝ → ℝ) := ∫ t, g t

structure Histogram (d M : ℕ) (D : Finset ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  zero : f 0 = 0
  valid : ∀ v ∈ D, Density (level v) (f v)
  outside : ∀ t ∉ Ioc (level d) (level M), total D f t = 0

variable {d M a z : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ}

namespace Histogram
variable (h : Histogram d M D f)
include h

lemma integrable : Integrable (total D f) :=
  integrable_finsetSum D (fun i hi => (h.valid i hi).integrable)

lemma nonneg (t : ℝ) : 0 ≤ total D f t :=
  Finset.sum_nonneg (fun i hi => ((h.valid i hi).bounds t).1)

lemma mass_nonneg : 0 ≤ area (total D f) := integral_nonneg h.nonneg

lemma size (t : ℝ) : total D f t ≤ D.card := by
  have he : total D f t ≤ ∑ _j ∈ D, (1:ℝ) :=
    Finset.sum_le_sum fun j hj => ((h.valid j hj).bounds t).2
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using he

lemma product : Integrable (fun t => total D f t * total D f t) := by
  apply h.integrable.mul_bdd (c := D.card) h.integrable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg t)]
    exact h.size t

theorem overlaps (ha : a < z) (hz : z ≤ 2*a) :
    2 * overlap (piece a z) (total D f) ≤ cost D a z := by
  have he : overlap (piece a z) (total D f) = ∑ j ∈ D, overlap (piece a z) (f j) := by
    unfold overlap total
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ (fun j hj =>
      (step_density ha hz).product _ (h.valid j hj).integrable)
  rw [he]
  exact (affordable_overlap ha hz h.zero h.valid).bound

theorem power_step (ha : a < z) (hz : z ≤ 2*a) :
    power (fun t => piece a z t + total D f t) ≤ power (total D f) + cost D a z + 1 := by
  have hp := step_density ha hz
  have hb := hp.product _ hp.integrable
  have hc := hp.product _ h.integrable
  have he : power (fun t => piece a z t + total D f t) =
      power (total D f) + 2*overlap (piece a z) (total D f) + overlap (piece a z) (piece a z) := by
    unfold power overlap
    rw [show (fun t => (piece a z t+total D f t)*(piece a z t+total D f t)) =
      fun t => total D f t*total D f t + 2*(piece a z t*total D f t) + piece a z t*piece a z t by
        funext t;ring]
    have hs : Integrable (fun t => total D f t*total D f t + 2*(piece a z t*total D f t)) :=
      h.product.add (hc.const_mul _)
    rw [integral_add hs hb,integral_add h.product (hc.const_mul _),integral_const_mul]
  rw [he]
  exact add_le_add (add_le_add_right (h.overlaps ha hz) _) (hp.overlap_le hp)

theorem dual (hd : d ≠ 0) (le : d ≤ M) (u : ℝ) :
    2*u * area (total D f) ≤ power (total D f) + u^2*(level M - level d) := by
  have bound : (∫ t, (2*u)*total D f t) ≤ ∫ t, total D f t*total D f t +
      (u^2)*band (level d) (level M) t := by
    apply integral_mono (h.integrable.const_mul _)
      (h.product.add ((band_integrable ..).const_mul _))
    intro t
    change 2*u * total D f t ≤ total D f t * total D f t + u^2 * band (level d) (level M) t
    by_cases inside : t ∈ Ioc (level d) (level M)
    · rw [band_one inside.1 inside.2]
      nlinarith [sq_nonneg (u-total D f t)]
    rw [h.outside _ inside,band,indicator_of_notMem inside]
    simp
  unfold area power
  rw [integral_const_mul,integral_add h.product ((band_integrable ..).const_mul _),
    integral_const_mul,band_area (level_le (Nat.pos_of_ne_zero hd) le)] at bound
  exact bound

end Histogram

end
end MultiplicationBudget.ReverseBounds
