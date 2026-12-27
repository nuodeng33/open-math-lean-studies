module

public import LogRank.VoteStep

/-!
An elementary averaging argument for a finite list of rectangles.
Concentration of the current shortfall is allowed. In that case
a zero vote suffices for the relaxed estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {G : Bool → X → Y → ℝ} {B h n m : ℕ} {C : ℝ}

def energy (f : X → Y → Bool) (B h n : ℕ) (G : Bool → X → Y → ℝ) :=
  mass (fun x y => shortfall f B h n G x y ^ 2)

theorem total_step (G : Bool → X → Y → ℝ) (f : X → Y → Bool) (B h n : ℕ)
    (b : Bool) (S : Finset X) (T : Finset Y) :
    energy f B h (n+1) (addVote G b S T) ≤ energy f B h n G +
      2*mass (fun x y => shortfall f B h n G x y *
        (1-(2:ℝ)^h*vote B f b S T x y)) + area X Y * payment B h ^ 2 := by
  apply (mass_mono (loss_step G f B h n b S T)).trans
  rw [← mass_const]
  simp only [mass,box,energy,sum_add_distrib,mul_sum]
  exact le_rfl

private theorem step_account {e e' W A M C n : ℝ}
    (hA : 0 ≤ A) (hc : 0 ≤ C) (hn : 0 ≤ n) (hm : 1 ≤ M)
    (ht : e' ≤ e + 2*W + A*M^2) (hw : C*W ≤ A*(n*M))
    (he : C*e ≤ A*M^2*(C*n+n^2)) :
    C*e' ≤ A*M^2*(C*(n+1)+(n+1)^2) := by
  have hx : 2*(A*(n*M)) ≤ A*M^2*(2*n+1) := by
    rw [show 2*(A*(n*M))=A*(M*(2*n)) by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)) hA
  linarith only [mul_le_mul_of_nonneg_left ht hc,hw,he,hx]

theorem Edge.iterate (hE : Edge f B h C) (hc : 0 < C) (n : ℕ) :
    ∃ G, Tally G n ∧ C * energy f B h n G ≤
      area X Y * payment B h ^ 2 * (C*n+(n:ℝ)^2) := by
  induction n with
  | zero =>
    refine ⟨0,fun d => ⟨?_,by simp⟩,?_⟩
    · intro w A _ _ S T
      simp [box]
    simp [energy,shortfall,residual,mass,box]
  | succ n ih =>
    obtain ⟨G,ht,he⟩ := ih
    obtain ⟨b,S,T,hw⟩ := hE.relax hc
      (mul_nonneg (Nat.cast_nonneg n) (payment_pos B h).le) (ht.short_bound f B h)
    refine ⟨_,ht.next b S T,?_⟩
    rw [Nat.cast_succ]
    have hm : 1 ≤ payment B h := by
      unfold payment
      exact le_add_of_nonneg_right (by positivity)
    exact step_account (by unfold area; positivity) hc.le (by positivity) hm
      (total_step G f B h n b S T) hw he

theorem Edge.average (hE : Edge f B h (m:ℝ)) (hm : 0 < m) :
    ∃ G, Tally G m ∧ energy f B h m G ≤ 2*area X Y*payment B h^2*m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨G,ht,he⟩ := hE.iterate hp m
  refine ⟨G,ht,le_of_mul_le_mul_left (he.trans_eq ?_) hp⟩
  ring

end LogRank.Positive
