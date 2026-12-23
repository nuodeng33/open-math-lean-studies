module

public import DiffuseObstruction.Calendar

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

variable {n h R j t r a K : ℕ}

lemma Window.reserve (w : Window K h R j n t)
    (gap : ((totalCost n-r:ℕ):ℝ)*SecondTerm.T n ≤ K*(n:ℝ)^2)
    (le : 2*a ≤ first n h) :
    (cut n h+2)*a+(totalCost n-r) ≤ (cut n h+2)*(2*(n-cut n h)+1) := by
  have pos := w.scale.cycle
  have lim : 2*(K*allowance n h t) ≤ n := by
    rw [←mul_assoc,mul_comm (2*K)]
    exact (Nat.mul_le_mul_left _ w.time).trans (fee_time w.scale.ph n t)
  have first_small := w.scale.first_le
  have fit : K*allowance n h t ≤ cut n h+2 := by unfold cut;omega
  have use : totalCost n-r ≤ (cut n h+2)*first n h := by
    apply (w.quota gap).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ fit
  apply (Nat.add_le_add_left use _).trans
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  unfold cut
  omega

lemma Window.many (w : Window K h R j n t)
    (pay : (totalCost n-r)*t ≤ n^2) (hz : 0 < minWidth h R j (layers t) n)
    (hr : 0 < R) :
    (totalCost n-r)*(1+3*(SharpLimits.pairCount h+1)) < (3^layers t*minWidth h R j (layers t) n)^2 :=
  exclusion_margin w.layers_lower (maximal_width w.scale.ph hr rfl hz) pay w.size.many
    (by positivity)

def lower {N f d h a r r' : ℕ} {p w ρ : ℝ}
    (s : Scheme N f d h r a p w ρ) (le : r' ≤ r) : Scheme N f d h r' a p w ρ :=
  { s with
    scale := (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr le) _) s.pp).trans s.scale }

theorem force {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ}
    {states : ℕ → Finset ℕ → Prop}
    (w : Window K h R j n t)
    (gap : ((totalCost n-r:ℕ):ℝ)*SecondTerm.T n ≤ K*(n:ℝ)^2)
    (le : 2*a ≤ first n h) (many : (totalCost n-r)*(1+3*(SharpLimits.pairCount h+1)) < a^2)
    (game : Branches n r fees initial states)
    {D M : Finset ℕ} (hs : states (cut n h) D) (hm : M ⊆ D)
    (high : ∀ z ∈ M, r < z) (sz : a ≤ M.card) :
    Repeated M (SharpLimits.pairCount h+1) := by
  have eq : cut n h + (n-cut n h) = n := Nat.add_sub_of_le (Nat.sub_le n _)
  have con := game.cut _ _ eq D hs 0 (Nat.zero_le _)
  exact forced_repetition con hm high sz (w.reserve gap le)
    (by rw [eq];omega) many

end
end MultiplicationBudget.DiffuseObstruction
