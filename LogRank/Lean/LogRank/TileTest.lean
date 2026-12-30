module

public import LogRank.TileCoset

/-! The retained set works at every digit for every subgroup tested by the sum estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

open Spread
variable [AddCommGroup G] [Fintype G] {S : Finset X} {β : ℝ}
variable [FiniteDimensional ℝ E]

theorem Best.test (h : Weak (grid x S)) (hb : 0 < β)
    (hs : Best x β S) (φ : grid x S →+ G)
    (hd : ∀ u : grid x S, φ u = 0 → ∃ v : grid x S, u = v+v)
    (hG : ∀ a : G, a+a = 0) (o : ↥S) (j : ℕ)
    (U : AddSubgroup G) (a : G) (c : ℝ) (hc : 0 ≤ c)
    (hu : exp (-c) ≤ ∑ v, if v-a ∈ U then
        (law (rowLaw o) (fun i => φ (shift x S o i))).val v else 0) :
    yieldAt (grid x S) j * (scale j + 8192) ≤
      scale j * log (Nat.card U) + copies β j * c := by
  obtain ⟨T,ht,hne,hh,hv⟩ := event_size o _ U a hu
  have hx := (hs.charge h hb φ hd hG U a o ht hne hv j).trans hh
  apply le_trans (h.discount j)
  let z := price (grid x S) (j+1) - price (grid x S) j - log (Nat.card U)
  have hz : scale j * z ≤ copies β j * c := by
    rcases le_total z 0 with ht | ht
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
        (by unfold scale; positivity) ht) (by positivity)
    · exact (mul_le_mul_of_nonneg_right (scale_credits hb j) ht).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity))
  unfold z at hz
  linarith only [hz]

end LogRank.Tile
