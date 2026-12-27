module

public import LogRank.CalibratedGrowth

/-! A single rectangle will simultaneously optimize an error test
and retain the rank and both prescribed feature spaces. We use
unnormalized error mass for the monotonicity step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {a D d : ℕ} {ε : ℝ}

def vol (S : Finset X) (T : Finset Y) := (S.card:ℝ)*T.card

def massFloor (f : X → Y → Bool) (b : Bool) (ε : ℝ) (S : Finset X) (T : Finset Y) :=
  max (ε*vol S T) (misses f S T b:ℝ)

omit [Fintype X] [Fintype Y] in
theorem vol_pos {S : Finset X} {T : Finset Y} (hs : S.Nonempty) (ht : T.Nonempty) :
    0 < vol S T := mul_pos (by exact_mod_cast card_pos.mpr hs)
      (by exact_mod_cast card_pos.mpr ht)

omit [Fintype X] [Fintype Y] in
theorem mass_rate {S : Finset X} {T : Finset Y} (hs : S.Nonempty) (ht : T.Nonempty) :
    massFloor f b ε S T = max ε (rate f b S T) * vol S T := by
  have hv := vol_pos hs ht
  rw [massFloor,max_mul_of_nonneg _ _ hv.le,rate]
  congr 1
  exact (div_mul_cancel₀ _ hv.ne').symm

theorem mass_mono (f : X → Y → Bool) (b : Bool) (hε : 0 < ε)
    (S : Finset X) (T : Finset Y) :
    massFloor f b ε S T ≤ massFloor f b ε univ univ := by
  apply max_le_max
  · refine mul_le_mul_of_nonneg_left ?_ hε.le
    unfold vol
    rw [card_univ,card_univ]
    exact_mod_cast Nat.mul_le_mul (card_le_univ S) (card_le_univ T)
  exact Nat.cast_le.mpr ((SparsePhase.count_inside _ _ _ _).ge.trans (SparsePhase.count_le _ _ _ _))

def Optimum (f : X → Y → Bool) (b : Bool) (ε : ℝ) (a d D : ℕ)
    (S : Finset X) (T : Finset Y) : Prop :=
  ∀ (A : Finset X) (B : Finset Y) (c : Bool), A.Nonempty → B.Nonempty →
    vol A B * (max ε (rate f b S T))^a * ((stableCost (block f S T) d:ℝ)^D)^(a+1) ≤
    vol S T * (max ε (rate f c A B))^a * ((stableCost (block f A B) d:ℝ)^D)^(a+1)

end LogRank.Correlation
