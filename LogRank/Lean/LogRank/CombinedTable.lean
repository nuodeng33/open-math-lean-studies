module

public import LogRank.GuardedPower
public import LogRank.GeneratorLower
public import LogRank.CoordinateExclusion

/-!
There are two lists. One generates the square. The other is minimal
modulo the columns. Both bounds use the very same column space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open ProductGrowth Paired Dilute LogRank.Positive

variable {I : Type} [Fintype I] {g : I → I → Bool} {t H k : ℕ}

def Lists (g : I → I → Bool) (H k : ℕ) : Prop :=
  let V := columns g
  let s := (bitMatrix g).rank
  ∃ D ≤ V, Generates D V ∧ 2 * dim (D*D) = dim D * dim D + dim D ∧
    2^k * dim D ≤ 4 * height s * s ∧
    ∃ C, Least V V C ∧ Generates (cut g C) V ∧
      H*(H-1) < dim C ∧ dim C ≤ dim D ∧ dim C + H*(H-1)+1 < s ∧
      2*inc V (C*C) = dim C * dim C + dim C ∧
      ∀ y, (bitMatrix g).col y ∈ C → (bitMatrix g).col y = 0

theorem Guard.lists [Nonempty I] (h : Guard g H) (hs : Function.swap g = g)
    (hu : Universal g (2^k) (bitMatrix g).rank) : Lists g H k := by
  have hr := h.large
  have hh : 2 ≤ H := by
    by_contra! hn
    have ht := (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (h.height.trans (show H ≤ 1 by omega)))
    omega
  have hx := hu.direct
  rw [← dim_columns g] at hx
  obtain ⟨D,hd,hg,he,hb⟩ := small_list hx (Nat.two_pow_pos _)
    (by rw [dim_columns]; omega) (columns_square g)
  rw [dim_columns] at hb
  obtain ⟨C,hc,hv,h₁,h₂,h₃⟩ := joint_interval h.joint (by rw [hs]; exact h.joint)
    (by omega) hh
  have ht := hc.2.2 D hd (hg.ge.trans le_sup_right)
  refine ⟨D,hd,hg,he,hb,C,hc,?_,h₁,ht,h₂,h₃,fun y hy => no_column hv hy⟩
  rwa [hs] at hv

structure Combined (g : I → I → Bool) (μ : I → I → ℝ) (H k t : ℕ) : Prop where
  large : H^8 ≤ (bitMatrix g).rank
  saving : height (bitMatrix g).rank^t ≤ k^(t+1)
  guard : Guard g H
  universal : Universal g (2^k) (bitMatrix g).rank
  joint : Joint g H
  symmetric : Function.swap g = g
  lists : Lists g H k
  nonnegative : ∀ x y, 0 ≤ μ x y
  transpose : Function.swap μ = μ
  probability : mass μ = 1
  smooth : Smooth μ (cap H H (bitMatrix g).rank)
  balanced : Balanced g H μ
  heavy : Heavy g H μ

theorem Combined.special {μ : I → I → ℝ} (h : Combined g μ H k t) :
    Special g t := by
  have hr := h.guard.large
  obtain ⟨D,hD,hg,he,hb,_⟩ := h.lists
  exact ⟨by omega,h.symmetric,k,h.saving,D,hD,hg,he,hb⟩

theorem build [Nonempty I] (h : Guard g H) (hs : Function.swap g = g)
    (hu : Universal g (2^k) (bitMatrix g).rank) (hl : H^8 ≤ (bitMatrix g).rank)
    (hk : height (bitMatrix g).rank^t ≤ k^(t+1)) :
    ∃ μ, Combined g μ H k t := by
  obtain ⟨μ,hn,ht,hm,hc,hb⟩ := (symmetric_dual hs).mp (h.no_edge hs)
  exact ⟨μ,hl,hk,h,hu,h.joint,hs,h.lists hs hu,hn,ht,hm,hc,hb,h.heavy hs hc hm⟩

end LogRank.Unified
