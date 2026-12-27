module

public import LogRank.VotePenalty

/-!
Weighted tests on bounded densities imply a single set of scores
whose powers win, including the contribution of every exceptional cell.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {G : Bool → X → Y → ℝ} {B h r n : ℕ}

theorem total_penalty (ht : Tally G n) (hn : 0 < n) (hb : 0 < B) (hr : 1 ≤ r)
    (h : ℕ) (f : X → Y → Bool) :
    let H := adjusted B h n G
    let t := degree B r
    (n:ℝ)^2*(2*area X Y+2*r*rowCost H f t false) ≤
      (n:ℝ)^2*rowCost H f t true + 16*r*(positions B h:ℝ)^t * energy f B h n G := by
  dsimp only
  have he : (2:ℝ)*area X Y = mass (fun _ : X => fun _ : Y => (2:ℝ)) :=
    (mul_comm _ _).trans (mass_const X Y _).symm
  rw [he]
  have hp := mass_mono (penalty ht hn hb hr h f)
  simp only [mass,box,rowCost,energy,ite_true,Bool.false_eq_true,ite_false,mul_sum,
    sum_add_distrib,mul_add] at *
  exact hp

private theorem enough {x y e R A U n M : ℝ}
    (hn : 0 < n) (hu : 0 ≤ U)
    (he : e ≤ 2*A*M^2*n) (hx : n = 32*R*U*M^2)
    (hr : 0 ≤ R)
    (hh : n^2*(2*A+2*R*y) ≤ n^2*x + 16*R*U*e) :
    A + 2*R*y ≤ x := by
  have hk : 16*R*U*e ≤ n^2*A := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*R*U)).trans_eq
    rw [hx]
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [hh,hk]

theorem edge_scores (he : Edge f B h (cap B h r)) (hb : 0 < B) (hr : 1 ≤ r) :
    ∃ G : Bool → X → Y → ℝ, (∀ d, Cost (G d) ((2:ℝ)^(h+3+B))) ∧
      Wins f G r (degree B r) := by
  let n := cap B h r
  have hn : 0 < n := cap_pos h hb hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨G,ht,hE⟩ := he.average hn
  let H := adjusted B h n G
  let t := degree B r
  have hx : (n:ℝ) = 32*r*(positions B h:ℝ)^t * payment B h^2 := by
    unfold n cap payment
    push_cast
    rfl
  have hh : area X Y + 2*r * rowCost H f t false ≤ rowCost H f t true := by
    exact enough hn' (by positivity) hE hx
      (Nat.cast_nonneg r) (total_penalty ht hn hb hr h f)
  have hp : 0 ≤ rowCost H f t false :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      pow_nonneg (ht.adjust_range hn B h _ x y).1 _
  exact ⟨H,ht.adjust_cost hn B h,
    (le_add_of_nonneg_right (by positivity)).trans hh,
    (le_add_of_nonneg_left (by unfold area; positivity)).trans hh,hp⟩

theorem Edge.drop [Nonempty X] [Nonempty Y] (he : Edge f B h (cap B h r))
    (hb : 0 < B) (hr : 4 ≤ r) (hf : (bitMatrix f).rank ≤ r) :
    Drop f r ((h+3+B)*degree B r+6) ∨
      Drop (Function.swap f) r ((h+3+B)*degree B r+6) := by
  obtain ⟨G,hc,hw⟩ := edge_scores he hb (by omega)
  exact hw.drop hc hf hr

end LogRank.Positive
