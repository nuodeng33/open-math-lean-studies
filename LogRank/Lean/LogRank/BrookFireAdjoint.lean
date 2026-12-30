module

public import LogRank.BrookFirePair
public import LogRank.BrookGradApply

/-! Pair the differential operator at its original cutoff with its full creation adjoint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {Y : FieldOf I} {H : J → FieldOf I}

def contractWord (T : Matrix I (J × Tape I h) ℝ) (H : J → FieldOf I) : FieldOf I :=
  raiseOne (applyWord T H)

theorem within_contractWord (T : Matrix I (J × Tape I h) ℝ)
    (hh : ∀ i, Within k (H i)) :
    Within (k-h+1) (contractWord T H) :=
  within_raiseOne (within_applyWord T hh)

theorem contractWord_pair (T : Matrix I (J × Tape I h) ℝ)
    (hy : Within k Y) (hh : ∀ i, Within m (H i))
    (hk : k ≤ d) (hm : m-h+1 ≤ d) :
    bracket d Y (contractWord T H) =
      ∑ j, ∑ x, bracket d (stream T x Y j) (wordPart x (H j)) := by
  have ht := within_applyWord T hh
  have he (i : I) := (part_adjoint i hy (ht i) hk hm).symm
  rw [contractWord,raiseOne,bracket_sum_right]
  simp only [he]
  simp only [applyWord,bracket_sum_right,bracket_smul_right]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [stream,bracket_sum_left,bracket_smul_left]

theorem contractWord_adjoint (T : Matrix I (J × Tape I h) ℝ) (hd : 1 ≤ d)
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    bracket d Y (contractWord T H) =
      ∑ j, bracket (d+h) (emitWord T Y j) (H j) := by
  have ht := (within_contractWord T hh).mono (show d-1-h+1 ≤ d by omega)
  rw [fire_bracket_shift hy ht le_rfl (Nat.le_add_right d h)]
  rw [contractWord_pair T hy hh (by omega) (by omega)]
  refine sum_congr rfl fun j _ => ?_
  exact (raiseMany_adjoint (fun x => within_stream T hy x j) (hh j)
    (by omega) (by omega)).symm

theorem contractWord_bound (T : Matrix I (J × Tape I h) ℝ) (hd : 1 ≤ d)
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i))
    {c E : ℝ} (hc : 0 ≤ c)
    (he : (∑ j, sqMean (d+h) (emitWord T Y j)) ≤ c^2*E) :
    |bracket d Y (contractWord T H)| ≤ c*√E*√(vsq d H) := by
  have hu : vsq (d+h) H = vsq d H :=
    sum_congr rfl fun j _ => sqMean_shift (hh j) (by omega) (by omega)
  rw [contractWord_adjoint T hd hy hh,← hu]
  exact fire_pair_bound hc he

end LogRank.Square.Fast.Brook
