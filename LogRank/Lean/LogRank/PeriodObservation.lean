module

public import LogRank.PeriodHeight

/-! One color per direction. The comparison uses two-sided menu observations with subunit total error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open StructureCompetition LogRankConjecture
variable [Fintype X] [Fintype Y] {g : X → Spread.Word Y → Bool} {S : Finset (Spread.Word Y)}
  {b c L d r : ℕ}

def Seen (f : X → Y → Bool) (c : ℕ) :=
  ∃ (a : Bool) (J : Type) (_ : Finite J) (_ : Nonempty J) (U : J → Set ℝ) (K : Set ℝ)
    (δ : ℝ), MenuObservation f a U K δ ∧ W U K (2^c) + 2*δ < 1

theorem faithful_menu (f : X → Y → Bool) (a : Bool) :
    MenuObservation f a (rectStrategy f a) (cellTarget f a) 0 := by
  refine ⟨cellTarget_compact _ _,cellTarget_nonempty _ _,rectStrategy_nonempty _ _,
    ?_,?_,?_,?_⟩
  · exact fun x hx => ⟨x,hx,(dist_self _).le⟩
  · exact fun x hx => ⟨x,hx,(dist_self _).le⟩
  · exact fun i => ⟨i,fun x hx => ⟨x,hx,(dist_self _).le⟩⟩
  exact fun i => ⟨i,fun x hx => ⟨x,hx,(dist_self _).le⟩⟩

theorem seen_iff (f : X → Y → Bool) (c : ℕ) :
    Seen f c ↔ ∃ b, Covers f b (2^c) := by
  constructor
  · rintro ⟨a,J,hj,hn,U,K,δ,obs,h⟩
    exact ⟨a,obs.decode (Nat.two_pow_pos _) h le_rfl⟩
  rintro ⟨a,ha⟩
  refine ⟨a,LegalRect f a,inferInstance,inferInstance,_,_,_,faithful_menu _ _,?_⟩
  have he := (faithful_menu f a).encode (Nat.two_pow_pos _) ha
  linarith only [he]

theorem unseen {f : X → Y → Bool} (hu : ¬ Seen f c) (a : Bool)
    {J : Type} [Finite J] [Nonempty J] {U : J → Set ℝ} {K : Set ℝ} {δ : ℝ}
    (obs : MenuObservation f a U K δ) :
    1-2*δ ≤ W U K (2^c) ∧ 1-4*δ ≤ W U K (2^c) - W_inf U K ∧ 1-4*δ ≤ Gamma U K :=
  obs.gap (Nat.two_pow_pos _) (fun hc => hu ((seen_iff _ _).mpr ⟨a,hc⟩))

def visible (g : X → Spread.Word Y → Bool) (c : ℕ) :=
  univ.filter fun t => Seen (diff g t) c

theorem visible_protocol (h : Fintype.card (Spread.Word Y) ≤ 2^b * (visible g c).card)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes g (denseCost (height r) b (menuCost (height r) c)) := by
  apply from_dense (Spread.binary_word Y) (binary_signs Y) h _ hr
  intro t ht
  obtain ⟨a,ha⟩ := (seen_iff _ _).mp (mem_filter.mp ht).2
  exact from_one hr ha

theorem all_but (hh : denseCost (height (commMatrix g).rank) b
    (menuCost (height (commMatrix g).rank) c) < detCommComplexity g) :
    ∃ E : Finset (Spread.Word Y), 2^b * E.card < Fintype.card (Spread.Word Y) ∧
      ∀ t ∉ E, ∀ a : Bool, ∀ {J : Type} [Finite J] [Nonempty J] {U : J → Set ℝ}
        {K : Set ℝ} {δ : ℝ}, MenuObservation (diff g t) a U K δ →
          1-2*δ ≤ W U K (2^c) ∧ 1-4*δ ≤ W U K (2^c) - W_inf U K ∧ 1-4*δ ≤ Gamma U K := by
  refine ⟨visible g c,lt_of_not_ge (fun h => hh.not_ge
    (visible_protocol h (r := (bitMatrix g).rank) le_rfl).cost_le),?_⟩
  intro t ht a J _ _ U K δ obs
  exact unseen (fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)) a obs

end LogRank.Periods
