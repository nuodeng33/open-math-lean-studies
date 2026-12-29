module

public import LogRank.VolumeObservation

/-! From a hard patch to a gap between any short observed menu and fully adaptive subspace choice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open RealMenu StructureCompetition

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {L : ℝ} {j : ℕ}

def Resistant (f : X → Y → Bool) (r q : ℕ) (L : ℝ) :=
  ∀ k j : ℕ, 0 < k → 0 < j → j ≤ 2^q →
    gap r k L ≤ freeMenuError f k j ∧
    W_inf (freeStrategy Y k) (targets f) = 0 ∧
    ∀ {I : Type} [Nonempty I] {S : I → Set (Y → ℝ)} {K : Set (Y → ℝ)} {η δ : ℝ},
      Observation f k S K η δ →
      gap r k L - 2*(η+δ) ≤ W S K j - W_inf S K

theorem Tough.resists (h : Tough f q L) (hr : (commMatrix f).rank ≤ r) :
    Resistant f r q L := by
  intro k j hk hj hn
  exact ⟨Tough.menu h hr hj hn (price_gap r k L).le,freeMenu_adaptive f hk,
    fun ht => Tough.robust h hr hk hj hn ht⟩

theorem Tough.competition (h : Tough f q L) (hr : (commMatrix f).rank ≤ r)
    (hk : 0 < k) : gap r k L ≤ Gamma (freeStrategy Y k) (targets f) := by
  exact Tough.advantage h hr hk (by decide : 0 < 1) (Nat.two_pow_pos _)
    (price_gap r k L).le

end LogRank.Volume
