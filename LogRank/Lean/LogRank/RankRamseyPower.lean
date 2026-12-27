module

public import LogRank.GraphExponent

/-! Exclude d vertices all joined to each other. With the convention
that ν is indexed by the allowed clique number this concerns ν_(d−1). -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

def PowerBound (u v : ℕ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ N : ℕ, 2^d ≤ N →
    ∃ p : ℕ, d^u ≤ p^v ∧ ∃ g : Layer N, Function.swap g = g ∧
      (∀ i, g i i = true) ∧ (bitMatrix g).rank^p ≤ N ∧ ¬ Clique g d

theorem power_bound {v : ℕ} (hv : 0 < v) (h : 2^v*3^u < 3^v) : PowerBound u v := by
  obtain ⟨m,hm,he⟩ := depth_growth h
  refine ⟨forbidden m,fun d hd N hN => ?_⟩
  obtain ⟨n,hn,ha,hb⟩ := window_depth hd
  have h₁ : width n ≤ d := by unfold forbidden at ha; omega
  have h₂ : 2^width n ≤ N := (Nat.pow_le_pow_right (by decide) h₁).trans hN
  obtain ⟨g,hs,hg,hr,hc⟩ := rank_ramsey (hm.trans_le hn) h₂
  have h₃ := (Nat.pow_le_pow_left hb.le u).trans (sharpen_rate hv (he n hn))
  have h₄ : 112*2^n*inverseRate n ≤ 3^n :=
    Nat.mul_div_le _ _
  exact ⟨inverseRate n,h₃,g,hs,hg,
    lower_exponent ((Nat.two_pow_pos _).trans_le hN) hr h₄,no_bigger hc ha⟩

theorem cube_bound : PowerBound 1 3 := power_bound (by decide) (by decide)

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 3000 in
theorem limit_example : PowerBound 369 1000 := power_bound (by decide) (by decide)

end LogRank.FourTree
