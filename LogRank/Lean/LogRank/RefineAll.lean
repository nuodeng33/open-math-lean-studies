module

public import LogRank.RefineAllBound

/-! For every rank cap, either the direct protocol is cheap enough or
one explicit choice of parameters reaches the advertised cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Real
set_option exponentiation.threshold 74000

private theorem all_aux (r q : ℕ) (h₀ : 2^96 ≤ q) (h₁ : 130000 ≤ q)
    (h₂ : log (q:ℝ) = 96*log 2) :
    let J := 2+log ((r:ℝ)+1)
    J ≤ 2633*√(J*log J) ∨
      ∃ k s B : ℕ, Parameters k s B ∧ r+1 ≤ B^(2878*k) ∧
        (B:ℝ)^72000+1 ≤ exp (2633*√(J*log J)) := by
  intro J
  have hj : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  rcases le_or_gt J All.boundary with h|h
  · exact Or.inl (All.small hj h)
  have hr : All.cap q 26 ≤ r := by
    by_contra! ht
    exact h.not_ge (All.low h₁ h₂ ht)
  obtain ⟨n,hn,hlo,hhi⟩ := All.first hr
  have hp : Parameters (n+1) (All.base q (n+1)) ((All.base q (n+1))^(n+1)) :=
    ⟨Nat.succ_pos _,h₀.trans (le_max_left _ _),le_max_right _ _,rfl⟩
  exact Or.inr ⟨_,_,_,hp,hhi,All.bound h₂ (by omega) hn
    (All.big_boundary.trans h.le) (All.high hn hlo)⟩

theorem all_parameters (r : ℕ) :
    let J := 2+log ((r:ℝ)+1)
    J ≤ 2633*√(J*log J) ∨
      ∃ k s B : ℕ, Parameters k s B ∧ r+1 ≤ B^(2878*k) ∧
        (B:ℝ)^72000+1 ≤ exp (2633*√(J*log J)) := by
  apply all_aux r (2^96) le_rfl (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_ofNat]

end LogRank.Refine
