module

public import LogRank.BoardInheritance

/-! For each remaining map, every valid observation of either color has a gap at small budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}

open BlockLift StructureCompetition

variable {m p : ℕ} [Fintype X] [Fintype B] {f : X → X → Bool}
  {g : Row s X → B → Bool} {e : Col s X → B} {t : B → B} {v : Bool}

variable [Fintype A]

structure Costly (m p : ℕ) (M : A → B → Bool) : Prop where
  panels : ∀ (v : Bool) (d k : ℕ), k ≤ 2^p → Panels.Family M v d k →
    2^(m*m/2) ≤ 2^p * d
  menus : ∀ (v : Bool) (d : ℕ), 0 < d → 2^p * d < 2^(m*m/2) → SwitchGap M v d

omit [Fintype X] in
theorem Costly.of_panels {M : A → B → Bool}
    (hp : ∀ (v : Bool) (d k : ℕ), k ≤ 2^p → Panels.Family M v d k → 2^(m*m/2) ≤ 2^p * d) :
    Costly m p M := by
  refine ⟨hp,?_⟩
  intro v d hd hm
  have hv : v.toNat ≤ 2^p :=
    (show v.toNat ≤ 1 by cases v <;> decide).trans (Nat.two_pow_pos p)
  have hn : ¬ Covers M v d := fun hc => hm.not_ge (hp v d _ hv (Panels.of_cover hc))
  exact ⟨hn,(no_cover_iff_gap _ _ hd).mp hn,rect_adaptive _ _,fun h => h.gap hd hn⟩

omit [Fintype X] in
theorem Costly.lower {M : A → B → Bool} (h : Costly m p M) :
    m*m/2 ≤ p + detCommComplexity M := by
  have hp := h.panels false _ _ (Nat.zero_le _) (Panels.of_cover ((computes_min M).covers false))
  rw [← pow_add] at hp
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp

theorem costly (hf : StableFamily m p f) {M : A → B → Bool} {l : Row s X → A}
    (he : ∀ u v, M (l u) (e v) = board s f u v) (x₀ : X)
    (hu : ∀ y, usable x₀ (fun u => M (l u)) e t y)
    (hr : (commMatrix M).rank ≤ (commMatrix (board s f)).rank + a)
    (hs : labelBits s a ≤ p) :
    Costly m p (Translates.change t M) := by
  apply Costly.of_panels
  intro b d k hk hd
  exact inherited (g := fun u => M (l u)) hf he x₀ hu
    ((rank_pullInputs M l id).trans hr) hs hk (hd.pull l id)

end LogRank.Switchboard
