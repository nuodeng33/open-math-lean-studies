module

public import LogRank.ChoiceReverseInterval

/-! Fit all budgets at once under an externally specified rank cap.
Only four further bits are lost by rounding the leaf width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

variable {R u : ℕ}

theorem fit_cap (hR : u+256 ≤ Nat.log 2 R) :
    ∃ s : ℕ, 64 ≤ s ∧ 2^(4*s+u) ≤ R ∧ height R ≤ 4*s+u+4 ∧
    ∀ k : ℕ, 2^(u+132)*k^4 ≤ R → k ≤ 2^(s-32) := by
  let s := (Nat.log 2 R-u)/4
  have hs : 64 ≤ s := by unfold s; omega
  have hh : height R ≤ 4*s+u+4 := by unfold s height; omega
  have hp : R ≠ 0 := by
    intro hz
    rw [hz,Nat.log_zero_right] at hR
    omega
  refine ⟨s,hs,(Nat.pow_le_pow_right (by decide) (by unfold s; omega :
      4*s+u ≤ Nat.log 2 R)).trans (Nat.pow_log_le_self _ hp),hh,?_⟩
  intro k hk
  have ht := hk.trans_lt ((lt_two_height R).trans_le (Nat.pow_le_pow_right (by decide) hh))
  rw [show 4*s+u+4 = u+132+(s-32)*4 by omega,pow_add 2 (u+132),pow_mul] at ht
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left ht.le (by positivity))

theorem overhead_mono (hb : b ≤ u) : overhead r b ≤ overhead r u := by
  unfold overhead rounds
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_div_right (height_mono hb)))

theorem at_cap [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (hb : b ≤ gain r (detCommComplexity f))
    (hR : overhead r b+256 ≤ Nat.log 2 R) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
      (F : A → B → Bool),
      (commMatrix F).rank ≤ R ∧ height R ≤ height (commMatrix F).rank+overhead r b+4 ∧
      b ≤ detCommComplexity F ∧
      detCommComplexity F ≤ height R+4+3*rounds b*detCommComplexity f ∧
      ∀ k : ℕ, 2^(overhead r b+132)*k^4 ≤ R →
        Resists F k b ∧ ¬ ProductRate.Patch F k b := by
  obtain ⟨s,hs,hrank,hh,hbudget⟩ := fit_cap hR
  obtain ⟨I,J,_,_,_,_,l,e,_,_,h⟩ := tower_interval hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h b hb s hs
  let F := tower (fun i j => f (l i) (e j)) s (rounds b)
  have ht := height_mono h₁
  have hv := height_mono hrank
  rw [SlotMix.binary] at ht hv
  refine ⟨Canopy I s (rounds b), Canopy J s (rounds b), inferInstance, inferInstance,
    inferInstance, inferInstance, F, h₂.trans hrank, by unfold F; omega, h₃,
    h₄.trans (by omega), ?_⟩
  intro k hk
  have hk' := h₅ k (hbudget k hk)
  exact ⟨hk'.1,hk'.2.1⟩

end LogRank.ChoiceTree
