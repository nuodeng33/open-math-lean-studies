module

public import LogRank.CanopyBase

/-! Nested restrictions paid by a drop in squared radius. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real Matrix Moment
open scoped Classical
variable {X H J : Type} [Fintype H] [Fintype J] {U V T : Finset X}
    {K : ℕ} {a b s R E : ℝ} {x : X → H → ℝ} {o : H → ℝ}


namespace Center

def Still (R E a : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ (t : ℝ), 1 ≤ t → ∀ p : H → ℝ, ∀ V ⊆ U,
    (∀ i ∈ V, R * ((x i-p) ⬝ᵥ (x i-p)) ≤ a-t) →
    (V.card:ℝ) ≤ U.card * exp (-(E*t))

theorem descend (hr : 0 < R) (ht : T.Nonempty) (E : ℝ) (n : ℕ)
    (ha : a ≤ n) (hx : ∀ i ∈ T, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a) :
    ∃ U ⊆ T, ∃ (p : H → ℝ) (b : ℝ), U.Nonempty ∧ 0 ≤ b ∧ b ≤ a ∧
      (∀ i ∈ U, R * ((x i-p) ⬝ᵥ (x i-p)) ≤ b) ∧ Still R E b U x ∧
      (T.card:ℝ) ≤ U.card * exp (E*(a-b)) := by
  induction n generalizing a o T with
  | zero =>
    have h₀ : 0 ≤ a := by
      obtain ⟨i,hi⟩ := ht
      exact (mul_nonneg hr.le (Angle.nn _)).trans (hx i hi)
    refine ⟨T,Subset.rfl,o,a,ht,h₀,le_rfl,hx,?_,by simp⟩
    intro t h₁ p V _ hv
    rcases V.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,card_empty,Nat.cast_zero]
      positivity
    have hs := (mul_nonneg hr.le (Angle.nn _)).trans (hv i hi)
    rw [Nat.cast_zero] at ha
    linarith only [h₁,hs,ha]
  | succ n ih =>
    by_cases h : Still R E a T x
    · have h₀ : 0 ≤ a := by
        obtain ⟨i,hi⟩ := ht
        exact (mul_nonneg hr.le (Angle.nn _)).trans (hx i hi)
      exact ⟨T,Subset.rfl,o,a,ht,h₀,le_rfl,hx,h,by simp⟩
    unfold Still at h
    push Not at h
    obtain ⟨t,h₁,p,V,hs,hv,hc⟩ := h
    have hn : V.Nonempty := card_pos.mp (by
      exact_mod_cast lt_trans (mul_pos (card_real ht) (exp_pos _)) hc)
    have hb : a-t ≤ n := by
      rw [Nat.cast_succ] at ha
      linarith only [ha,h₁]
    obtain ⟨W,hw,q,b,hn',hb₀,hl,hq,hf,ht'⟩ := ih hn hb hv
    refine ⟨W,hw.trans hs,q,b,hn',hb₀,?_,hq,hf,?_⟩
    · linarith only [hl,h₁]
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at hc
    apply hc.le.trans
    apply (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans
    rw [mul_assoc,← Real.exp_add,show E*(a-t-b)+E*t = E*(a-b) by ring]

end Center

end LogRank.Canopy
