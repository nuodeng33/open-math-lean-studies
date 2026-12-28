module

public import LogRank.TwiceCover

/-! The universal one-order threshold for two-valued recovery. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}

open NilTest
variable {T V : Finset ℕ}

theorem larger {C : ℝ} (h : CoversFits T k d C) (hsub : T ⊆ V) :
    CoversFits V k d C := by
  intro X Z _ _ z x f p a L R ε ha ho he hl ht hr hs hp hz hn
  dsimp only
  intro hv hq hw
  exact h z x f p a L R ε ha ho he hl ht hr hs hp hz hn hv hq
    (fun t ht' => hw t (hsub ht'))

theorem two_through_eleven (hk : 1 ≤ k) (hu : k ≤ 11) (hd : 2*k ≤ d) :
    CoversFits {2} k d 1 := by
  rcases le_or_gt k 5 with h|h
  · exact larger (covers_empty hk h) (empty_subset _)
  exact from_two h hu hd (mem_singleton_self _)

theorem forced_third_or_fourth {C : ℝ} (h : CoversFits T k d C)
    (hk : 12 ≤ k) (hd : 2*k ≤ d) : 2 ∈ T ∧ (3 ∈ T ∨ 4 ∈ T) := by
  obtain ⟨t,ht,h₁,h₂⟩ := h.band hd (s := 2) (by decide) hk
  refine ⟨h.two_mem (by omega) hd,?_⟩
  rcases (by omega : t = 3 ∨ t = 4) with rfl|rfl
  · exact Or.inl ht
  exact Or.inr ht

theorem only_two_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversFits {2} k d C) ↔ k ≤ 11 := by
  constructor
  · rintro ⟨C,h⟩
    by_contra! hh
    have hn := (forced_third_or_fourth h hh hd).2
    simp at hn
  exact fun h => ⟨1,two_through_eleven hk h hd⟩

theorem min_only_two_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversMin {2} k d C) ↔ k ≤ 11 :=
  (exists_congr fun _ => minimum_iff hk hd).trans (only_two_iff hk hd)

theorem one_order_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ t : ℕ, ∃ C : ℝ, CoversMin {t} k d C) ↔ k ≤ 11 := by
  constructor
  · rintro ⟨t,C,h⟩
    by_contra! hbad
    obtain rfl : 2 = t := mem_singleton.mp (CoversMin.two_mem h hd (by omega))
    exact hbad.not_ge ((min_only_two_iff hk hd).mp ⟨C,h⟩)
  exact fun hu => ⟨2,(min_only_two_iff hk hd).mpr hu⟩

end LogRank.PairTest
