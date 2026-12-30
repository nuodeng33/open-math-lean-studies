import TwinSignal

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I]
  {E : I → I → ℤˣ → Prop}
variable [Fintype I]

def marked (σ : Equiv.Perm I) (z : I → Bool) : Lifted I :=
  joined σ (fun i => sheet (z i))

theorem marker_iff (hc : Connected E) (σ τ : Equiv.Perm I) (x y : I → Bool) :
    Travel E (marked σ x) (marked τ y) ↔ orientationBit x = orientationBit y :=
  exactly_two hc σ.bijective τ.bijective

theorem indistinguishable (hc : Connected E) (σ : Equiv.Perm I) (x : I → Bool)
    (S : Finset I) {i : I} (hi : i ∉ S) :
    ∃ y, ¬ Travel E (marked σ x) (marked σ y) ∧ ∀ j ∈ S, marked σ x j = marked σ y j := by
  refine ⟨sheetFlip i x, ?_, fun j hj => ?_⟩
  · rw [marker_iff hc,flip_one]
    rcases Int.units_eq_one_or (orientationBit x) with h|h <;> simp [h]
  · simp only [marked,joined,flip_hidden hi x j hj]

theorem same_target (hc : Connected E) (σ τ : Equiv.Perm I) (x y : I → Bool) :
    Travel E (marked σ x) (marked τ y) ↔ bitTarget x = bitTarget y := by
  rw [marker_iff hc]
  rcases Int.units_eq_one_or (orientationBit x) with h|h <;>
    rcases Int.units_eq_one_or (orientationBit y) with g|g <;> simp [bitTarget,h,g]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem law [Nonempty I] (c : DoubleCover G)
    {Γ : Positions I c → Positions I c → ℤˣ → Prop} (hc : Connected Γ) :
    (∀ (σ τ : Equiv.Perm (Positions I c)) (x y : Positions I c → Bool),
      Travel Γ (marked σ x) (marked τ y) ↔ bitTarget x = bitTarget y) ∧
    (∀ (σ : Equiv.Perm (Positions I c)) x (S : Finset (Positions I c)) i, i ∉ S →
      ∃ y, ¬Travel Γ (marked σ x) (marked σ y) ∧
        ∀ j ∈ (S : Finset (Positions I c)), marked σ x j = marked σ y j) ∧
    (∀ (f : (Positions I c → Bool) → ℝ) (r : ℝ), (∃ g, faceSum g ∧ ∀ z, |f z - g z| ≤ r) ↔
      |reading c f| ≤ calibration I c * (2 ^ (Fintype.card I * Fintype.card G) * r)) ∧
    (∀ r : ℝ, (∃ g : (Positions I c → Bool) → ℝ,
      faceSum g ∧ ∀ z, |bitTarget z - g z| ≤ r) ↔ 1/2 ≤ r) ∧
    0 < reading c (bitTarget (I := Positions I c)) :=
  ⟨same_target hc,fun σ x S _ hi => indistinguishable hc σ x S hi,
    minimum_error c,boundary,full_bit c⟩

end
end RulingTrace
