module

public import LogRank.ChoiceTreeInterval

/-! At every attainable level the loss is proportional to three to the height while the logarithmic rank overhead grows as two to the height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

/-- A single example defeats all eligible budgets on all eligible
rectangles. The rank cap and the actual rank have comparable bit lengths. -/
theorem level (hL : 1024*2^h ≤ Nat.log 2 r) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 8*height (commMatrix f).rank ∧
      4*3^h ≤ detCommComplexity f ∧
      detCommComplexity f ≤ height r+204*3^h ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k : ℕ, 2^(408*2^h+132)*k^4 ≤ r → ∀ b ≤ 4*3^h,
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  obtain ⟨s,hs,ht,hh,hu⟩ := fit_height hL
  obtain ⟨X,Y,_,_,_,_,f,hf,h₁,h₂,h₃⟩ := build hs h
  have hd := height_mono hf
  rw [SlotMix.binary] at hd
  have hp : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
  have hq : 4*s ≤ height r := by unfold height; omega
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,
    h₁.trans (rank_cap hL ht),by omega,JointAddress.depth (h₃ 1 (Nat.one_le_pow _ _ (by decide))),
    by omega,SlotMix.every (computes_min f),?_⟩
  intro k hk b hb
  have hn := (h₃ k (fit_budget hs hh hk)).mono hb
  exact ⟨hn,hn.no_patch⟩

theorem select_level (hL : 1024 ≤ ℓ) :
    ∃ h : ℕ, 1024*2^h ≤ ℓ ∧ ℓ < 2048*2^h := by
  have hx : 0 < ℓ/1024 := by omega
  let h := Nat.log 2 (ℓ/1024)
  have h₀ : 2^h ≤ ℓ/1024 := Nat.pow_log_le_self _ hx.ne'
  have h₁ : ℓ/1024 < 2^(h+1) := lt_two_height _
  rw [pow_succ] at h₁
  exact ⟨h,by omega,by omega⟩

end LogRank.ChoiceTree
