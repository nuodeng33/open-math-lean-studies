module

public import RankCompetition.TR05.BundleBudget

/-!
The last three modes in a decreasing split. When the original
number of parameters is at least six times the largest remaining
mode, rounding at both levels is harmless, even for side length two.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {a b c k s : ℕ}

theorem twice_le (ha : 2 ≤ a) (h : 3*(k-1) < a) : 2*k ≤ a := by omega

theorem tiny (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : a ≤ 3)
    (hu : 12*(k-1) < a*b) : 2*(k-1)+(a+b) ≤ a*b := by
  have h₁ := Nat.mul_le_mul_right b hh
  have h₂ := Nat.mul_le_mul_right (b-1) ha
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₃ : a ≤ a*b := by simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ b by omega)
  omega

theorem bottom_cost {t : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) (ht : t ≤ k)
    (hs : (c-1)*(t-1) ≤ 2*(k-1)) (hu : 12*(k-1) < a*b) (hk : 0 < k) :
    2*(k-t)+t*(a+b) ≤ a*b := by
  by_cases hx : a ≤ 3 ∨ b ≤ 3
  · have hm : a*b ≤ 3*c := by
      rcases hx with hx|hx
      · exact Nat.mul_le_mul hx hbc
      rw [mul_comm]
      exact Nat.mul_le_mul hx hac
    have h₀ : t ≤ 1 := by
      by_contra! h
      have hi := Nat.mul_le_mul_left (c-1) (show 1 ≤ t-1 by omega)
      omega
    interval_cases t
    · simp
      have := Nat.mul_le_mul_right b ha
      omega
    rw [one_mul]
    rcases hx with hx|hx
    · exact tiny ha hb hx hu
    rw [add_comm a b,mul_comm a b]
    rw [mul_comm a b] at hu
    exact tiny hb ha hx hu
  push Not at hx
  have h₁ : 2*(a+b) ≤ a*b := by
    have h' := Nat.mul_le_mul_right a (show 4 ≤ b by omega)
    have h'' := Nat.mul_le_mul_right b (show 4 ≤ a by omega)
    nlinarith only [h',h'']
  have h₂ := Nat.mul_le_mul_right (c-1) h₁
  have h₃ := Nat.mul_le_mul_right (c-1) hu.le
  have h₄ := Nat.mul_le_mul_left (2*(k-1)) (show a+b+c ≤ 3*c by omega)
  have h₅ := Nat.mul_le_mul_right (a+b-2) hs
  apply le_of_mul_le_mul_right _ (show 0 < c-1 by omega)
  by_cases hz : t = 0
  · subst t
    have h := Nat.mul_le_mul_right b ha
    simp only [zero_mul,add_zero,Nat.sub_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨t,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, k = t+1+v := ⟨k-(t+1),by omega⟩
  obtain ⟨c,rfl⟩ : ∃ u, c = u+1 := ⟨c-1,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ u, a = u+2 := ⟨a-2,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,show t+1+v-1=t+v by omega,
    show a+2+b-2=a+b by omega] at h₂ h₃ h₄ h₅ ⊢
  nlinarith only [h₂,h₃,h₄,h₅]

end RankCompetition.TR05.Bundles
