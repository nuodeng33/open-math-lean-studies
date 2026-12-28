module

public import ReverseBounds.Count

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

variable {M n c b z a : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ}

/-- The terminal segment shrinks to zero length in a cancellation with z ≤ a. -/
def tilt (a z : ℕ) := if a < z then width a z else 0

lemma tilt_range (ht : z ≤ 2*a) : tilt a z ∈ Icc (0:ℝ) 1 := by
  unfold tilt
  split
  next lt => exact width_range lt ht
  exact ⟨le_rfl,zero_le_one⟩

lemma Density.flat (v z : ℕ) {g : ℝ → ℝ} (hg : Density (level v) g) :
    overlap (strip (level z) 0) g ≤ 1/2 := by
  have hp := strip_density (level z) (x := 0) ⟨le_rfl,zero_le_one⟩
  have h : overlap (strip (level z) 0) g ≤ ∫ t, (1/2:ℝ)*g t := by
    apply integral_mono (hp.product _ hg.integrable) (hg.integrable.const_mul _)
    intro t
    have bound : strip (level z) 0 t ≤ 1/2 := by
      rcases le_or_gt t (level z) with early|late
      · exact strip_half (by simpa using early)
      rw [strip_late _ late]
      norm_num
    exact mul_le_mul_of_nonneg_right bound (hg.bounds _).1
  rw [integral_const_mul] at h
  linarith [hg.area]

lemma tilt_affordable (ht : z ≤ 2*a) (zero : f 0 = 0)
    (ok : ∀ j ∈ D, Density (level j) (f j)) :
    Affordable D a z (fun v => overlap (strip (level z) (tilt a z)) (f v)) := by
  rw [tilt]
  split
  next h => exact affordable_overlap h ht zero ok
  next h =>
    have old : overlap (strip (level z) 0) (f 0) = 0 := by simp [zero,overlap]
    refine ⟨old.le,fun j hj => (Density.flat j z (ok j hj)).trans (by norm_num),
      fun j hj _ => Density.flat j z (ok j hj),?_,?_⟩
    · intro j _ le
      rw [show j = 0 by omega]
      exact old.le
    intro j hj _ _ _ hm
    linarith only [Density.flat j z (ok j hj),Density.flat (a+j) z (ok _ hm)]

lemma tilt_start (ht : z ≤ 2*a) (hz : 4 ≤ z) :
    level 1 ≤ level z + tilt a z - 2 := by
  have he : level 4 = 2 := by
    rw [show 4 = 2*2 from rfl,level_mul (by decide) (by decide),level_two];norm_num
  have hu : level 1 = 0 := by simp [level]
  linarith only [hu,level_le (by decide) hz,(tilt_range ht).1,he]

theorem Histogram.add_tilt (h : Histogram 1 M D f) (fresh : z ∉ D)
    (ht : z ≤ 2*a) (hz : 4 ≤ z) (le : z ≤ M) :
    ∃ q, Histogram 1 M (insert z D) q ∧
      power (total (insert z D) q) ≤ power (total D f) + cost D a z + 1 ∧
      q z = strip (level z) (tilt a z) ∧ ∀ j ∈ D, q j = f j := by
  let g := strip (level z) (tilt a z)
  have hx := tilt_range ht
  have hp := strip_density (level z) hx
  let q := Function.update f z g
  have hg : q z = g := Function.update_self ..
  have hi (j : ℕ) (hj : j ∈ D) : q j = f j := Function.update_of_ne
    (by intro e;exact fresh (e ▸ hj)) _ _
  have eq : total (insert z D) q = fun t => g t + total D f t := by
    funext t
    rw [total,Finset.sum_insert fresh,hg]
    exact congrArg (g t + ·) (Finset.sum_congr rfl (fun j hj => by rw [hi j hj]))
  refine ⟨q,⟨?_,?_,?_⟩,?_,hg,hi⟩
  · rw [show q 0 = f 0 from Function.update_of_ne (by omega) _ _,h.zero]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · rwa [hg]
    rw [hi j mem]
    exact h.valid _ mem
  · intro t hm
    have out : g t = 0 := by
      rcases le_or_gt t (level 1) with small|large
      · exact strip_early hx.2 (small.trans (tilt_start ht hz))
      exact hp.late ((level_le (by omega) le).trans_lt
        (lt_of_not_ge (fun ht => hm ⟨large,ht⟩)))
    simp only [eq,out,h.outside t hm,add_zero]
  have he : overlap g (total D f) = ∑ j ∈ D, overlap g (f j) := by
    unfold overlap total
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ (fun j hj => hp.product _ (h.valid j hj).integrable)
  have hb := hp.product _ hp.integrable
  have hc := hp.product _ h.integrable
  have id : power (total (insert z D) q) =
      power (total D f) + 2*overlap g (total D f) + overlap g g := by
    unfold power overlap
    rw [eq,show (fun t => (g t+total D f t)*(g t+total D f t)) =
      fun t => total D f t*total D f t + 2*(g t*total D f t) + g t*g t by funext t;ring]
    have hs : Integrable (fun t => total D f t*total D f t + 2*(g t*total D f t)) :=
      h.product.add (hc.const_mul _)
    rw [integral_add hs hb,integral_add h.product (hc.const_mul _),integral_const_mul]
  rw [id,he]
  exact add_le_add (add_le_add_right (tilt_affordable ht h.zero h.valid).bound _)
    (hp.overlap_le hp)

end
end MultiplicationBudget.ReverseBounds
