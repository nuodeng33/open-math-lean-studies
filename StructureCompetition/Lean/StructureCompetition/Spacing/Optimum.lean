module

public import StructureCompetition.Spacing.Prefix
public import StructureCompetition.Spacing.Quantiles

/-!
# The optimal level from the reciprocal integral

The local implications are only used at two fixed thresholds at a time.
A bounded comparison sequence follows from the upper construction.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

structure Assumptions (P : Problem) (c₀ : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  fine : Fine P
  confined : Confined P
  family : Family c₀ G
  law : ∀ c > c₀, ThresholdLaw P c (G c)

def IsLevel (c₀ : ℝ) (G : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  c₀ < c ∧ total (G c) = 1

/-- A menu with no marked positions, also useful to extend sequences
over finitely many inessential initial indices. -/
noncomputable def emptyMenu : Menu where
  r := 0
  node := fun i => i
  left := by simp
  right := by simp
  ordered := by intro i hi; exact_mod_cast Nat.le_succ i
  strict := by intro i _ h; omega

namespace Assumptions

variable {P : Problem} {c₀ c : ℝ} {G : ℝ → ℝ → ℝ} (h : Assumptions P c₀ G)
include h

theorem exists_unique_level : ∃! u, IsLevel c₀ G u := h.family.exists_unique_level

theorem feasible : ∀ᶠ N in atTop, ∃ m : Menu, P.Valid N m := by
  obtain ⟨d, hd, ht⟩ := h.family.below
  filter_upwards [eventually_good_menu h.fine (h.family.positive hd) ht (h.law d hd)] with N hN
  obtain ⟨m, hm, -⟩ := hN
  exact ⟨m, hm⟩

theorem optimal_sequence : ∃ M : ℕ → Menu, ∀ᶠ N in atTop,
    P.Valid N (M N) ∧ P.value N (M N) = P.optimum N := by
  have h₁ (N : ℕ) : ∃ m : Menu, (∃ m' : Menu, P.Valid N m') →
      P.Valid N m ∧ P.value N m = P.optimum N := by
    by_cases hn : ∃ m' : Menu, P.Valid N m'
    · obtain ⟨m, hm⟩ := P.exists_optimal N hn
      exact ⟨m, fun _ => hm⟩
    · exact ⟨emptyMenu, fun he => (hn he).elim⟩
  choose M hM using h₁
  exact ⟨M, h.feasible.mono fun N hn => hM N hn⟩

/-- All capacities and menus at an index are compared to the same
level c. The lower bound applies to the entire feasible family. -/
theorem lower (hs : IsLevel c₀ G c) {a : ℝ} (ha : a < c) :
    ∀ᶠ N in atTop, a < P.optimum N := by
  obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hs.1 ha)
  obtain ⟨hd₀, had⟩ := max_lt_iff.mp hd
  have ht : 1 < total (G d) := hs.2 ▸ h.family.anti hd₀ hs.1 hdc
  filter_upwards [h.feasible, eventually_above h.fine h.confined (h.family.positive hd₀)
    (h.law d hd₀) ht] with N hN hu
  obtain ⟨m, hm, he⟩ := P.exists_optimal N hN
  exact (had.trans (hu m hm)).trans_eq he

theorem upper (hs : IsLevel c₀ G c) {a : ℝ} (ha : c < a) :
    ∀ᶠ N in atTop, P.optimum N < a := by
  obtain ⟨d, hcd, hda⟩ := exists_between ha
  have hd₀ := hs.1.trans hcd
  have ht : total (G d) < 1 := (h.family.anti hs.1 hd₀ hcd).trans_eq hs.2
  filter_upwards [eventually_good_menu h.fine (h.family.positive hd₀) ht (h.law d hd₀)]
    with N hN
  obtain ⟨m, hm, _, _, hv⟩ := hN
  exact (P.optimum_le N m hm).trans_lt (hv.trans_lt hda)

theorem optimum_tendsto (hs : IsLevel c₀ G c) : Tendsto P.optimum atTop (𝓝 c) :=
  tendsto_order.mpr ⟨fun _ ha => h.lower hs ha, fun _ ha => h.upper hs ha⟩

end Assumptions

end StructureCompetition.Spacing
