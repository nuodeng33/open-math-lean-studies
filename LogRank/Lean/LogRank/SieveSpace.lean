module

public import LogRank.SieveSquare

/-! A single population and test for a whole family of subspaces fixed before the matrix list. -/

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

def Light (V : LogRank.Angle.Functions H) (B : Matrix H L ℝ) (τ : ℝ) : Prop :=
  ∀ v : H → ℝ, v ∈ V → v ⬝ᵥ v = 1 →
    ∀ s : ℝ, 0 ≤ s → opLE B s → Aim.level B v ≤ max τ (s/2)

theorem in_subspaces (V : Y → LogRank.Angle.Functions H)
    {W : LogRank.Angle.Functions H} (hW : ∀ i, V i ≤ W) (hw : finrank ℝ W ≤ r)
    (hV : ∀ i, finrank ℝ (V i) ≤ t^(2*a)) (ha : a ≤ d) (hr : r ≤ t^e)
    (hs : Frost.Scale d e t) (hT : T.Nonempty) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r d t)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ charge t d a * log ((r:ℝ)^2 + 1) ∧
      ∀ (I L K : Type) [Fintype I] [Fintype L] [Fintype K],
      ∀ A : Y → Matrix H I ℝ, listRank (fun i => flat (A i)) ≤ r →
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d a t)^2)⁻¹) →
      U.card ≤ 2 * (U.filter fun i => Light (V i) (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹).card := by
  let P (i : Y) := Classical.choice (LogRank.Angle.frameOfSpace (V i))
  obtain ⟨U,hu,R,hne,hR,hc,h⟩ := crossed_contraction_cut
    (fun i => basisTarget (P i) t a) ha hr hs hT (fun i => basisTarget_cost _ (hV i) hs.pos)
      ((basisTarget_rank P hW).trans hw)
  refine ⟨U,hu,R,hne,hR,hc.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add ?_ le_rfl)) (zero_lt_one.trans (fee_gt hs a)).le),?_⟩
  · exact_mod_cast (basisTarget_square (t := t) (a := a) P hW).trans (Nat.pow_le_pow_left hw 2)
  intro I L K _ _ _ A hspan Q S hQ b hb he hp
  apply (h I L K A hspan Q S hQ b hb he hp).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  intro v hv hu' s hs' ho
  exact Aim.Good.level_le (hh _ (basisTarget_cover (P i) hs.pos a hu' hv)) hs' ho

end LogRank.Sieve
