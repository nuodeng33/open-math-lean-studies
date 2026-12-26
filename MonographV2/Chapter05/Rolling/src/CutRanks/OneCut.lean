module

public import CutRanks.BoundedWidth

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds

variable {b m r n k l : ℕ} {u : ℝ}

lemma cost_real (n : ℕ) : (totalCost n : ℝ) = (n:ℝ)^2 + 4*n + 1 := by
  unfold totalCost
  push_cast
  rfl

lemma roof_level_nonneg (hm : 0 < m) : 0 ≤ level (roof m) := by
  have he : 1 ≤ roof m := Nat.succ_le_of_lt (by unfold roof; positivity)
  simpa [level] using level_le (by decide : 0 < 1) he

lemma history_short {K : Type} [Field K] [CharZero K] {V : Space K} {p : K[X]}
    (h : History b n V) (hit : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r ≤ totalCost n := by
  obtain ⟨_,_,_,_,pay⟩ := h.readout hit hi
  unfold totalCost
  omega

lemma compare_budget (hn : n ≤ m) (hu : 0 ≤ u) (room : 2*u ≤ m)
    (kmin : 2*(m:ℝ)/3 - 1 - (m-n:ℝ) ≤ k)
    (bound : 2*u*((k:ℝ)-2)+r ≤ totalCost n+(n:ℝ)+1/2+u^2*level (roof m)) :
    2*u*(2*(m:ℝ)/3-3)+r ≤ totalCost m+(m:ℝ)+1/2+u^2*level (roof m) := by
  have le : (n:ℝ) ≤ m := by exact_mod_cast hn
  have he := mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ (m:ℝ)+n-2*u by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [cost_real] at bound ⊢
  linarith only [bound,mul_le_mul_of_nonneg_left kmin hu,he,le]

/-- A single chronological cut after about two thirds of the budget.
No bound on the actual intermediate degrees is required. -/
theorem single_cut (h : IndependentPoint b m r) (hm : 0 < m) (hu : 0 ≤ u)
    (room : 2*u ≤ m) (fit : 2*u^2*breadth m ≤ 2*(m:ℝ)/3) :
    2*u*(2*(m:ℝ)/3-3)+r ≤ totalCost m+(m:ℝ)+1/2+u^2*level (roof m) := by
  obtain ⟨K,_,_,p,n,W,hn,hist,hit,hd,hi⟩ := h.history
  have hr := history_short hist hit hi
  have hm' : r ≤ totalCost m := by
    unfold totalCost at hr ⊢
    have he := Nat.pow_le_pow_left hn 2
    omega
  let l := (m+2)/3
  have h₁ : (m:ℝ) ≤ 3*l := by exact_mod_cast (show m ≤ 3*l by unfold l;omega)
  have h₂ : 3*(l:ℝ) ≤ m+2 := by exact_mod_cast (show 3*l ≤ m+2 by unfold l;omega)
  rcases le_or_gt l n with enough|few
  · let k := n-l
    have kn : k+l=n := Nat.sub_add_cancel enough
    have ek : (k:ℝ)+l = n := by exact_mod_cast kn
    have fit' : 2*u^2*breadth m ≤ 2*(l:ℝ)+1 := by linarith only [h₁,fit]
    have hs := history_packed (k := k) (l := l) (by rwa [kn]) hit hd hi hm hm' hu fit'
    rw [kn] at hs
    exact compare_budget hn hu room (k := k) (by linarith only [h₂,ek]) (by linarith only [ek,hs])
  have nr : (n:ℝ) ≤ l := by exact_mod_cast few.le
  apply compare_budget hn hu room (k := 0) (by push_cast;linarith only [nr,h₂])
  have he : (r:ℝ) ≤ totalCost n := by exact_mod_cast hr
  have nonneg := mul_nonneg (sq_nonneg u) (roof_level_nonneg hm)
  push_cast
  linarith only [hu,he,nonneg,Nat.cast_nonneg (α := ℝ) n]

end
end MultiplicationBudget.CutRanks
