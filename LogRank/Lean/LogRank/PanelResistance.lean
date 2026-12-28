module

public import LogRank.PanelProduct

/-! The perturbation and the rank of each covering rectangle are independent choices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture

variable {X : Type} [Fintype X] {p : ℕ}

/-- Both colours impose the lower bound, even for rectangles allowed
to contain entries of the other colour. -/
structure Resistant (m p : ℕ) (f : X → X → Bool) : Prop where
  rank : 2^(m-1) ≤ (commMatrix f).rank ∧ (commMatrix f).rank ≤ 2^(131331*m)
  depth : m*m/2 ≤ detCommComplexity f ∧ detCommComplexity f ≤ 8192*m*m+m+1
  panels : ∀ b d k, k ≤ 2^p → Panels.Family f b d k → 2^(m*m/2) ≤ d
  covers : ∀ b d, Covers f b d → 2^(m*m/2) ≤ d

theorem Resistant.gap {f : X → X → Bool} (h : Resistant m p f)
    (b : Bool) {d : ℕ} (hd : 0 < d) (hk : d < 2^(m*m/2)) : SwitchGap f b d := by
  have hn : ¬ Covers f b d := fun hc => hk.not_ge (h.covers b d hc)
  refine ⟨hn,(no_cover_iff_gap _ _ hd).mp hn,rect_adaptive _ _,?_⟩
  intro I _ _ S A δ hs
  exact hs.gap hd hn

theorem resists (B : Board n) (hn : n = 64*m) (hp : 0 < p)
    (hm : 2097152*p ≤ m) (g : Indexed n (2^m) → Indexed n (2^m) → Bool)
    (hg : (commMatrix g).rank ≤ 2^p) : Resistant m p (changeBy (mark B (2^m)) g) :=
  ⟨noisy_rank B hn hp hm hg,noisy_depth B hn hp hm hg,
    fun b _ _ hk => many_panels B hn hp hm hg b hk,
    fun b _ => noisy_cover B hn hp hm hg b⟩

structure StableFamily (m p : ℕ) (f : X → X → Bool) : Prop where
  light : Light f (262658*m+2)
  large : Large f (2^(131329*m+1)-1)
  raw : Resistant m p f
  changed : ∀ g : X → X → Bool, (commMatrix g).rank ≤ 2^p → Resistant m p (changeBy f g)

theorem stable_family (hp : 0 < p) (hm : 2097152*p ≤ m) :
    ∃ f : Indexed (64*m) (2^m) → Indexed (64*m) (2^m) → Bool, StableFamily m p f := by
  obtain ⟨B⟩ := board_exists (show 0 < 64*m by omega)
  have hl : 16 ≤ m := by omega
  refine ⟨mark B (2^m),light_mark B rfl hl,large_mark B rfl hl,?_,resists B rfl hp hm⟩
  let Z (_ _ : Indexed (64*m) (2^m)) := false
  have hz : (commMatrix Z).rank ≤ 2^p := by
    have h : (bitMatrix Z).rank ≤ false.toNat :=
      bit_block_rank (f := Z) id id (fun _ _ => rfl)
    exact h.trans (Nat.zero_le _)
  have he : changeBy (mark B (2^m)) Z = mark B (2^m) := by
    funext x y
    simp [changeBy,Z]
  exact he ▸ resists B rfl hp hm Z hz

end LogRank.BlockLift
