module

public import LogRank.PhotonFilterSignal
public import LogRank.PhotonRows

/-! A whole branch of the decision tree has the same filtered qubit even
when the carrier vectors vary with the row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix StatePick Real
open scoped Classical
variable {X I J : Type} [Fintype I] [Fintype J] {S : Finset X} {s c : ℝ}

def readTest (R : Matrix (J × Bool) I ℝ) (H : Matrix Bool Bool ℝ) (b : ℝ) :=
  pull R (Angle.liftM J H) b

private theorem avg_eq (M : Matrix X I ℝ) (P : Matrix I I ℝ) (hs : S.Nonempty)
    (h : ∀ i ∈ S, M i ⬝ᵥ P *ᵥ M i = c) : (avg M S * P).trace = c := by
  apply mul_left_cancel₀ (StatePick.card_pos hs).ne'
  rw [scaled_trace, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl h

private theorem avg_le (M : Matrix X I ℝ) (P : Matrix I I ℝ) (hs : S.Nonempty)
    (h : ∀ i ∈ S, M i ⬝ᵥ P *ᵥ M i ≤ c) : (avg M S * P).trace ≤ c := by
  apply le_of_mul_le_mul_left _ (StatePick.card_pos hs)
  rw [scaled_trace, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

theorem branch (M : Matrix X I ℝ) (u : X → J → ℝ)
    (R : Matrix (J × Bool) I ℝ) (hr : Halo.bounded R 1)
    (hm : ∀ x, M x ⬝ᵥ M x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hs : S.Nonempty) (h : ∀ x ∈ S, R *ᵥ M x = marker s (u x)) :
    Observation (readTest R) (avg M S) (qubit s) := by
  constructor
  · intro H a
    apply avg_eq _ _ hs
    intro i hi
    rw [readTest, pull_linear, h i hi, marker_form s _ (hu i), marker_norm s _ (hu i), hm]
  · intro H a
    apply avg_le _ _ hs
    intro i hi
    have hh := pull_square hr (Angle.liftM J H) a (M i)
    rw [Angle.lift_t, ← Angle.lift_product, h i hi, marker_form s _ (hu i),
      marker_norm s _ (hu i), hm] at hh
    exact hh
  intro H a
  apply avg_le _ _ hs
  intro i hi
  have hh := pull_right hr (Angle.liftM J H) a (M i)
  rw [Angle.lift_t, ← Angle.lift_product, h i hi, marker_form s _ (hu i),
    marker_norm s _ (hu i), hm] at hh
  exact hh

theorem signal_branch (z : X → I → ℝ) (u : X → J → ℝ) (L : Matrix J I ℝ)
    {a : ℝ} (ha : 1 ≤ a)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hs : S.Nonempty) (h : ∀ x ∈ S, L *ᵥ z x = s • u x) :
    Observation (readTest (extractor L (1/√a))) (avg (signal z u) S) (qubit (1/√a*s)) :=
  branch (signal z u) u _ (extractor_bound L ha hl) (signal_unit z u hz hu) hu hs
    (fun x hx => extract_signal z u L _ s x (h x hx))

end LogRank.Photon
