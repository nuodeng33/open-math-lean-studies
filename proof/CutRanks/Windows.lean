module

public import CutRanks.Mass

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds MeasureTheory

def tolerance (m : ℕ) := level (m+1)-level m
def roof (m : ℕ) := 16*m^3
def breadth (m : ℕ) := 2+2*tolerance m
def window (m y : ℕ) := band (level y-2-tolerance m) (level y+tolerance m)
def majorant (m : ℕ) (A : Finset ℕ) (t : ℝ) := band 0 (level (roof m)) t +
  ∑ y ∈ A, window m y t

variable {A D : Finset ℕ} {f : ℕ → ℝ → ℝ} {m b r x y : ℕ}

lemma tolerance_pos (hm : 0 < m) : 0 < tolerance m := sub_pos.mpr (level_lt hm (by omega))

lemma close_logs (hm : 0 < m) (small : m*r ≤ y) (yp : 0 < y)
    (xp : 0 < x) (le : x ≤ y+r) : level x ≤ level y+tolerance m := by
  have h : m*x ≤ (m+1)*y := by nlinarith only [Nat.mul_le_mul_left m le,small]
  have hl := level_le (show 0 < m*x by positivity) h
  rw [level_mul hm xp,level_mul (by omega) yp] at hl
  unfold tolerance
  linarith only [hl]

lemma roof_big (hm : 0 < m) (hr : r ≤ totalCost m) : 2*(m*r) ≤ roof m := by
  have le : r ≤ 8*m^2 := by unfold totalCost at hr; nlinarith
  unfold roof
  nlinarith only [Nat.mul_le_mul_left m le]

lemma majorant_nonneg (m : ℕ) (A : Finset ℕ) (t : ℝ) : 0 ≤ majorant m A t :=
  add_nonneg (band_bounds ..).1 (Finset.sum_nonneg fun _ _ => (band_bounds ..).1)

lemma majorant_one (hm : 0 < m) (hr : r ≤ totalCost m) (h : Histogram 1 b D f)
    (close : ∀ x ∈ D, ∃ y ∈ A, x ≤ y+r ∧ y ≤ x+r)
    {t : ℝ} (hit : total D f t ≠ 0) : 1 ≤ majorant m A t := by
  obtain ⟨pos,x,hx,lo,hi⟩ := total_window h hit
  have xp : 0 < x := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,level,Nat.cast_zero,Real.logb_zero] at hi
    linarith
  unfold majorant
  by_cases low : x ≤ roof m
  · rw [band_one pos (hi.trans (level_le xp low))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (band_bounds ..).1)
  obtain ⟨y,hy,hxy,hyx⟩ := close x hx
  have he := roof_big hm hr
  have rg := Nat.le_mul_of_pos_left r hm
  have yp : 0 < y := by omega
  have a := close_logs hm (show m*r ≤ y by omega) yp xp hxy
  have d := close_logs hm (show m*r ≤ x by omega) xp yp hyx
  have hw : window m y t = 1 := band_one (by linarith only [lo,d]) (hi.trans a)
  refine le_trans ?_ (le_add_of_nonneg_left (band_bounds ..).1)
  exact hw.ge.trans (Finset.single_le_sum (f := fun j => window m j t)
    (fun _ _ => (band_bounds ..).1) hy)

lemma majorant_integrable (m : ℕ) (A : Finset ℕ) : Integrable (majorant m A) :=
  (band_integrable ..).add (integrable_finsetSum _ fun _ _ => band_integrable ..)

lemma majorant_area (hm : 0 < m) (A : Finset ℕ) :
    (∫ t, majorant m A t) = level (roof m) + breadth m * A.card := by
  have hpos : 0 ≤ level (roof m) := by
    have le : 1 ≤ roof m := Nat.succ_le_of_lt (by unfold roof; positivity)
    simpa [level] using level_le (by decide : 0 < 1) le
  have hw (y : ℕ) : (∫ t, window m y t) = breadth m := by
    unfold window breadth
    rw [band_area (by linarith [tolerance_pos hm] : level y-2-tolerance m ≤ level y+tolerance m)]
    ring
  have ints (y : ℕ) (_ : y ∈ A) : Integrable (window m y) := band_integrable ..
  unfold majorant
  rw [integral_add (band_integrable ..) (integrable_finsetSum _ ints),
    band_area hpos,sub_zero,integral_finsetSum _ ints]
  simp_rw [hw]
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end MultiplicationBudget.CutRanks
