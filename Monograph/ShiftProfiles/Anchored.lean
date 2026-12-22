module

public import ShiftProfiles.Rows

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {P : Route K} {r n t i h : ℕ}
  {A J : Finset ℕ} {W : Space K} {x : ℕ → K[X]} {Γ : ℕ → Finset K}

lemma width_of_long (hw : FiniteDimensional K W) (f : Long h W n) :
    n*(h+1) ≤ width W h := by
  obtain ⟨u,hu,free⟩ := f
  have le : family u ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hu i
  have rank := free.rank le_rfl (shifted hw h) (multiply_left le)
  rw [low_dim] at rank
  exact rank

lemma long_score (hw : FiniteDimensional K W) (hr : h ≤ r) (f : Long h W n)
    (nz : W ≠ ⊥) :
    ((n:ℝ)-1)*((h:ℝ)+1) ≤ score W r := by
  have le : (n:ℝ)*((h:ℝ)+1) ≤ width W h := by exact_mod_cast width_of_long hw f
  apply le_trans _ (score_mono hw nz hr)
  unfold score
  linarith only [le]

lemma anchors_count [CharZero K] (rows : Rows P W t J x Γ) (hw : FiniteDimensional K W)
    (sel : Anchors h h x (pool J t) A) (hr : h ≤ r) (nz : W ≠ ⊥) :
    ((A.card:ℝ)-1)*((h:ℝ)+1) ≤ score W r := by
  have aux : Anchors h (0+h) x (pool J t) A := by simpa only [Nat.zero_add] using sel
  have long := lift_to (zero_long h (W ⊓ ⊥)) (bot_le : (⊥:Space K) ≤ low K 0)
    (fun i hi => Submodule.mem_sup_left (rows.mem i hi)) aux
  rw [Nat.zero_add] at long
  exact long_score hw hr long nz

lemma anchors_small [CharZero K] {u v : ℝ}
    (rows : Rows P W t J x Γ) (hw : FiniteDimensional K W)
    (sel : Anchors h h x (pool J t) A) (hr : h ≤ r) (nz : W ≠ ⊥)
    (scale : v ≤ u*((h:ℝ)+1)) (low : score W r < v) : (A.card:ℝ) < u+1 := by
  have lt := (anchors_count rows hw sel hr nz).trans_lt (low.trans_le scale)
  have smaller := lt_of_mul_lt_mul_right lt (by positivity)
  linarith

end
end MultiplicationBudget.ShiftProfiles
