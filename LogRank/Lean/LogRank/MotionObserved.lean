module

public import LogRank.MotionNavigation

/-! An obstruction to private motion implies a stable two-color obstruction at one public shift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

open LogRankConjecture StructureCompetition
variable [Fintype X] [Fintype Y]

omit [Fintype G] [AddCommGroup G] in
theorem menus (hc : ∀ t, Seen (Translates.change (ρ t) g) c) (hr : (bitMatrix g).rank ≤ r) :
    ∀ t, Computes (Translates.change (ρ t) g) (menuCost (height r) c) := by
  intro t
  obtain ⟨a,h⟩ := (seen_iff _ _).mp (hc t)
  exact from_one hr h

theorem private_menus [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ) (hc : ∀ t, Seen (Translates.change (ρ t) g) c)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes (moveBit g ρ) (privateBits (height r) (menuCost (height r) c)) :=
  private_action hG hχ ha (menus hc hr) hr

theorem public_gap [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ)
    (hd : privateBits (height (commMatrix g).rank) (menuCost (height (commMatrix g).rank) c)
      < detCommComplexity (moveBit g ρ)) :
    ∃ t, ∀ a : Bool, ∀ {J : Type} [Finite J] [Nonempty J] {U : J → Set ℝ}
      {K : Set ℝ} {δ : ℝ}, MenuObservation (Translates.change (ρ t) g) a U K δ →
        1-2*δ ≤ W U K (2^c) ∧ 1-4*δ ≤ W U K (2^c) - W_inf U K ∧ 1-4*δ ≤ Gamma U K := by
  have hn : ¬ ∀ t, Seen (Translates.change (ρ t) g) c :=
    fun hc => hd.not_ge (private_menus hG hχ ha hc (r := (bitMatrix g).rank) le_rfl).cost_le
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  exact ⟨t,fun a _ _ _ _ _ _ obs => unseen ht a obs⟩

theorem navigation [Fintype Z] (p : ℕ → Y → Y)
    (hp : Fintype.card (Set.range (p 0)) ≤ 2^b) (he : p k = id)
    (hd : ∀ j < k, ∃ (ρ : Spread.Word Z → Y → Y) (a : Y → Spread.Word Z), Acts ρ ∧
      (∀ y, p (j+1) y = ρ (a y) (p j y)) ∧
      ∀ t, Seen (Translates.change (ρ t) g) c) :
    let l := height (commMatrix g).rank
    detCommComplexity g ≤ b+1+k*privateBits l (menuCost l c) := by
  apply Computes.cost_le
  apply navigate (Spread.binary_word Z) (binary_signs Z) (r := (bitMatrix g).rank) le_rfl p hp he
  intro j hj
  obtain ⟨ρ,a,ha,hp',hc⟩ := hd j hj
  exact ⟨ρ,a,ha,hp',menus hc le_rfl⟩

end LogRank.Motion
