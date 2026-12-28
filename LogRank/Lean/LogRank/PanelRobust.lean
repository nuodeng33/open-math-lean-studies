module

public import LogRank.PanelNormal

/-! Quantitative lower bounds in terms of the original communication matrix.
A single table is selected before any of the changes of colour or the covers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture
variable {X : Type} [Fintype X] {p : ℕ}

structure HardTable (f : X → X → Bool) : Prop where
  depth : height (commMatrix f).rank ^ 2 ≤ detCommComplexity f * loss ∧
    detCommComplexity f ≤ 8194 * height (commMatrix f).rank ^ 2
  panels : ∀ b d k, k^loss ≤ (commMatrix f).rank → Panels.Family f b d k →
    2^(height (commMatrix f).rank ^ 2) ≤ d^loss
  menus : ∀ b d, 0 < d → d^loss < 2^(height (commMatrix f).rank ^ 2) → SwitchGap f b d

theorem hard_of_resists (hp : 0 < p) (hm : m = 2097152*p)
    {f : X → X → Bool} (h : Resistant m p f) : HardTable f := by
  have hs : 16 ≤ m := by omega
  refine ⟨h.depth_range hs,?_,?_⟩
  · intro b d k hk hc
    exact normalized_panels hs h.rank.2 (h.panels b d k (small_rank hm h.rank.2 hk) hc)
  intro b d hd hl
  exact h.gap b hd (lt_of_not_ge fun hh => hl.not_ge (normalized_panels hs h.rank.2 hh))

structure ResistantTable (f : X → X → Bool) : Prop where
  light : Light f (262660 * height (commMatrix f).rank)
  large : Large f (2^(131330 * height (commMatrix f).rank)-1)
  raw : HardTable f
  changed : ∀ g : X → X → Bool, (commMatrix g).rank ^ loss ≤ (commMatrix f).rank →
    HardTable (changeBy f g)

omit [Fintype X] in
theorem Large.mono {f : X → X → Bool} {a b : ℕ} (h : Large f a) (he : a ≤ b) : Large f b := by
  intro I J _ _ u v s t hs hS ht hT
  obtain ⟨U,V,c,ha,hc⟩ := h I J u v s t hs hS ht hT
  exact ⟨U,V,c,(div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (by exact_mod_cast he) (1:ℝ)) 2)).trans
    ha,hc⟩

theorem stable_to_table {f : X → X → Bool} (hp : 0 < p) (hm : m = 2097152*p)
    (h : StableFamily m p f) : ResistantTable f := by
  have hs := h.raw.height_floor
  refine ⟨?_,h.large.mono (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (by omega)) 1),hard_of_resists hp hm h.raw,?_⟩
  · intro I J _ _ _ _ u v t ht ht'
    apply (h.light I J u v t ht ht').trans
    exact_mod_cast (show 262658*m+2 ≤ 262660 * height (commMatrix f).rank by omega)
  intro g hg
  exact hard_of_resists hp hm (h.changed g (small_rank hm h.raw.rank.2 hg))

theorem unbounded_resistance (N : ℕ) :
    ∃ (X : Type) (_i : Fintype X) (f : X → X → Bool),
      N < (commMatrix f).rank ∧ ResistantTable f := by
  let p := N+1
  let m := 2097152*p
  have hp : 0 < p := Nat.succ_pos _
  obtain ⟨f,hf⟩ := stable_family hp (le_refl m)
  have hN : N ≤ m-1 := by unfold m p; omega
  exact ⟨_,inferInstance,f,Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide) hN).trans hf.raw.rank.1),stable_to_table hp rfl hf⟩

end LogRank.BlockLift
