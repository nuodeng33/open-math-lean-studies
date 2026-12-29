module

public import LogRank.VolumeBoth
public import StructureCompetition.Perturbation

/-! Stability under two-sided perturbations of targets and of the families of available real strategies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open RealMenu StructureCompetition

variable [Fintype X] [Fintype Y] [Nonempty I]
    {f : X → Y → Bool} {S : I → Set (Y → ℝ)} {K : Set (Y → ℝ)}
    {η δ L : ℝ} {j : ℕ}

/-- Neither the observed family nor the exact one has to be finite. -/
structure Observation (f : X → Y → Bool) (k : ℕ) (S : I → Set (Y → ℝ))
    (K : Set (Y → ℝ)) (η δ : ℝ) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  live : ∀ i, (S i).Nonempty
  ahead : ∀ x ∈ targets f, ∃ y ∈ K, dist x y ≤ δ
  back : ∀ y ∈ K, ∃ x ∈ targets f, dist y x ≤ δ
  forward : ∀ i, ∃ j, ∀ x ∈ K, strategyErr S j x ≤ strategyErr (freeStrategy Y k) i x + η
  reverse : ∀ j, ∃ i, ∀ x ∈ targets f, strategyErr (freeStrategy Y k) i x ≤ strategyErr S j x + η

theorem Observation.bounds (h : Observation f k S K η δ)
    (hk : 0 < k) (hj : 0 < j) :
    freeMenuError f k j - (η+δ) ≤ W S K j ∧ W_inf S K ≤ η+δ := by
  have hw := W_perturbation_bound (freeStrategy Y k) S (targets_compact f) (targets_nonempty f)
    h.compact h.nonempty h.ahead h.back h.forward h.reverse j hj
  have hi := W_inf_perturbation_bound (freeStrategy Y k) S (targets_compact f) (targets_nonempty f)
    h.compact h.nonempty (freeStrategy_nonempty Y k) h.live h.ahead h.back h.forward h.reverse
  rw [freeMenu_adaptive f hk,zero_sub,abs_neg] at hi
  unfold freeMenuError
  exact ⟨by linarith only [(abs_le.mp hw).2],(abs_le.mp hi).2⟩

theorem Tough.robust (ht : Tough f q L) (hr : (commMatrix f).rank ≤ r)
    (hk : 0 < k) (hj : 0 < j) (hq : j ≤ 2^q) (h : Observation f k S K η δ) :
    gap r k L - 2*(η+δ) ≤ W S K j - W_inf S K := by
  obtain ⟨h₁,h₂⟩ := h.bounds hk hj
  have he := Tough.menu ht hr hj hq (price_gap r k L).le
  linarith only [h₁,h₂,he]

end LogRank.Volume
