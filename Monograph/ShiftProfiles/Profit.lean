module

public import ShiftProfiles.Fit

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter ReverseBounds

variable {c γ C β δ u x : ℝ} {l j m r b a J : ℕ} {z y : ℝ}

lemma objective (h : Choice c γ C β δ l j) (low : (a:ℝ) ≤ γ*m)
    (py : 0 ≤ y) (pz : 0 ≤ z) (bound : (J:ℝ)*z ≤ m)
    (eq : z = y/(2*(l+2))) :
    profit γ l * (m*y) - (l:ℝ)*m ≤
      (2*(l:ℝ)*z-2*(γ*y)-l)*((m:ℝ)-4*a) - (J:ℝ)*l*z^2 := by
  have form : profit γ l * (m*y) =
      (l:ℝ)*z*((m:ℝ)-8*γ*m) - 2*γ*y*m := by
    rw [profit,eq]
    ring
  rw [form]
  have pg := h.pos
  linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ (l:ℝ)*z by positivity),
    mul_le_mul_of_nonneg_right low (show 0 ≤ (l:ℝ)*z by positivity),
    show 0 ≤ (2*(γ*y)+l)*(a:ℝ) by positivity]

lemma Frame.objective_bound (f : Frame γ C β δ l j m u x) :
    (slotCap l u:ℝ)*((x*u^11)/(2*(l+2))) ≤ m := by
  have hx := f.amount
  have ht := f.pos
  have base : (slotCap l u:ℝ) ≤ 2*((l:ℝ)+2)*u := Nat.floor_le (by positivity)
  rw [f.eq,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right base (show 0 ≤ x*u^11 by positivity)]

theorem profit_bound (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j)
    (hc : c < 1/2) (hit : IndependentPoint b m r)
    (near : (m:ℝ)^2-c*(m:ℝ)^2/u ≤ r) :
    profit γ l * ((m:ℝ)^2/u) - (l:ℝ)*m + r ≤ totalCost m := by
  have hr : r ≤ totalCost m := by
    obtain ⟨K,_,_,p,n,V,hn,hist,mem,_,hi⟩ := hit.history
    exact (history_short hist mem hi).trans (cost_mono hn)
  have hx := f.amount
  have ht := f.pos
  rw [f.scale]
  apply le_trans _ (finite_bound hit (f.parameters h hc hr near) ((x*u^11)/(2*(l+2))))
  exact add_le_add_left (objective h (f.skipped h.pos).2.2 (by positivity) (by positivity)
    f.objective_bound rfl) _

end
end MultiplicationBudget.ShiftProfiles
