module

public import LogRank.SieveSpan

/-! Individual ranks reduce the power charged for the probe, even with arbitrary subsequent right maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



open Module
open MatchScale (cutWidth)

/-- Only individual ranks and the rank of the list enter the bounds.
The output transform does not have to be contractive. -/
theorem low_rank (A : Y → Matrix H I ℝ)
    (ha : a ≤ d) (hr : r*t^(2*a) ≤ t^e)
    (hs : Frost.Scale d e t) (hT : T.Nonempty)
    (hspan : listRank (fun i => flat (A i)) ≤ r) (hA : ∀ i, (A i).rank ≤ t^(2*a)) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth (r*t^(2*a)) d t)) ℝ,
      U.Nonempty ∧ LogRank.Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ charge t d a * log (((r*t^(2*a):ℕ):ℝ)^2 + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d a t)^2)⁻¹) →
      U.card ≤ 2 * (small U A S ((t^d:ℕ):ℝ)⁻¹).card := by
  have ht : 0 < t := hs.pos
  obtain ⟨W,hw,hm⟩ := common_space hA
  have hw' := hw.trans (Nat.mul_le_mul_right (t^(2*a)) hspan)
  obtain ⟨U,hu,R,hne,hR,hc,hr'⟩ := in_subspaces (fun i => LinearMap.range (A i).mulVecLin)
    hm hw' (fun i => (Matrix.finrank_range_mulVecLin _).trans_le (hA i)) ha hr hs hT
  refine ⟨U,hu,R,hne,hR,hc,?_⟩
  intro L K _ _ Q S hQ b hb he hp
  have hsr := hspan.trans (Nat.le_mul_of_pos_right r (Nat.pow_pos ht (n := 2*a)))
  apply (hr' I L K A hsr Q S hQ b hb he hp).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, Light.op hh (by positivity) ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨Sᵀ *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩

end LogRank.Sieve
