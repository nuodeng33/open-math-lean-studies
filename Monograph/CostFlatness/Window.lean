module

public import CostFlatness.Height
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

def box (p : Row) := band (p.y-4) (p.y+2)

variable (p q : Row)

lemma box_int : Integrable (box p) := band_integrable ..
lemma box_sq : Integrable (fun t => box p t^2) := by
  have eq : (fun t => box p t^2) = box p := by
    funext t
    by_cases h : t ∈ Set.Ioc (p.y-4) (p.y+2)
    · rw [box,band_one h.1 h.2,one_pow]
    rw [box,band,Set.indicator_of_notMem h,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [eq]
  exact box_int p

lemma box_mass : (∫ t, box p t) = 6 := by
  rw [box,band_area (show p.y-4 ≤ p.y+2 by linarith)]
  ring

lemma box_pos (t : ℝ) : 0 ≤ box p t := (band_bounds ..).1

lemma box_contains (h : p.close q) (t : ℝ) : q.ρ t * box p t = q.ρ t := by
  by_cases ht : t ∈ Set.Ioc (q.y-2) q.y
  · obtain ⟨hl,hr⟩ := abs_le.mp h
    rw [box,band_one (by linarith only [ht.1,hr] : p.y-4 < t)
      (by linarith only [ht.2,hl]),mul_one]
  have zero : q.ρ t = 0 := LocalFlags.profile_window q.step ht
  rw [zero,zero_mul]

lemma last_unit (t : ℝ) (lo : p.y-1 < t) (hi : t ≤ p.y) : 1/2 ≤ p.ρ t := by
  rw [p.middle,strip,band_one (by linarith only [lo,p.range.2] : p.y+p.x-2 < t) hi]
  linarith only [(band_bounds (p.y-p.x) p.y t).1]

def shift (k : ℕ) := (k:ℝ)-2

lemma box_shifts (t : ℝ) :
    box p t ≤ 2*∑ k ∈ Finset.range 6, p.ρ (t+shift k) := by
  by_cases ht : t ∈ Set.Ioc (p.y-4) (p.y+2)
  · let k := ⌊p.y+2-t⌋₊
    have hk : (k:ℝ) ≤ p.y+2-t := Nat.floor_le (sub_nonneg.mpr ht.2)
    have hk' : p.y+2-t < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have mem : k ∈ Finset.range 6 := mem_range.mpr (by
      exact_mod_cast (show (k:ℝ) < 6 by linarith only [ht.1,hk]))
    have big := last_unit p (t+shift k) (by unfold shift;linarith only [hk'])
      (by unfold shift;linarith only [hk])
    have sub := single_le_sum (f := fun j => p.ρ (t+shift j))
      (fun _ _ => (p.bounds _).1) mem
    rw [box,band_one ht.1 ht.2]
    linarith only [big,sub]
  rw [box,band,Set.indicator_of_notMem ht]
  exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => (p.bounds _).1))

end
end MultiplicationBudget.CostFlatness
