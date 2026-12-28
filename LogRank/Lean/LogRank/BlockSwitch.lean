module

public import LogRank.BlockSwitchRank

/-! A fixed board has small product tests but large rectangle budgets
for both colours, uniformly over all local output changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open LogRankConjecture StructureCompetition
variable {n m k D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

structure SwitchProfile (m : ℕ) (f : X → X → Bool) : Prop where
  rank : 2^(2*m-4) ≤ (commMatrix f).rank ∧ (commMatrix f).rank ≤ 2^(131328*m+4)
  depth : m*m ≤ detCommComplexity f + 3 ∧ detCommComplexity f ≤ 8192*m*m+2
  large : Large f (2^(131328*m+3))
  light : Light f (262656*m+6)
  expensive : ∀ (c : Bool) (k : ℕ), Covers f c k → 2^(m*m) ≤ 8*k

theorem switch_profile (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) : SwitchProfile m (twist B u v) :=
  ⟨twist_rank B hn hm u v,twist_depth B hn hm u v,large_twist B hn hm u v,
    cheap_twist B hn hm u v,fun c _ => expensive_both B hn hm u v c⟩

theorem switch_exists (hm : 16 ≤ m) :
    ∃ B : Board (64*m), ∀ u v : TwistInput (64*m) → Bool,
      SwitchProfile m (twist B u v) := by
  obtain ⟨B⟩ := board_exists (show 0 < 64*m by omega)
  exact ⟨B,switch_profile B rfl hm⟩

structure SwitchGap (f : X → Y → Bool) (c : Bool) (k : ℕ) : Prop where
  no_cover : ¬ Covers f c k
  cost : 1 ≤ menuError f c k
  adaptive : W_inf (rectStrategy f c) (cellTarget f c) = 0
  robust : ∀ {I : Type} [Finite I] [Nonempty I] {S : I → Set ℝ} {A : Set ℝ} {δ : ℝ},
    MenuObservation f c S A δ →
    1-2*δ ≤ W S A k ∧ 1-4*δ ≤ W S A k - W_inf S A ∧ 1-4*δ ≤ Gamma S A

private theorem gap_of_missing {f : X → Y → Bool} {c : Bool}
    (hk : 0 < k) (hc : ¬ Covers f c k) : SwitchGap f c k := by
  refine ⟨hc,(no_cover_iff_gap _ _ hk).mp hc,rect_adaptive _ _,?_⟩
  intro I _ _ S A δ h
  exact h.gap hk hc

theorem SwitchProfile.gap {f : X → X → Bool} (h : SwitchProfile m f)
    (c : Bool) (hk : 0 < k) (hu : 8*k < 2^(m*m)) : SwitchGap f c k :=
  gap_of_missing hk fun hc => hu.not_ge (h.expensive c k hc)

theorem switch_deleted (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) (U V : Finset (TwistInput n))
    (hd : (3*D+1)*Fintype.card (Square n) ≤ D*(U.card+V.card))
    (hk : 0 < k) (hu : 8*k*D < 2^(m*m)) :
    SwitchGap (fun x : ↥U => fun y : ↥V => twist B u v x.val y.val) c k :=
  gap_of_missing hk fun hc => hu.not_ge (expensive_density B hn hm u v c U V hd hc)

end LogRank.BlockLift
