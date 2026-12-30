module

public import LogRank.BrookRotateTensor

/-! Exchange at all positions, reduced to one matrix-weighted first-slot pairing. -/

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

def headPair (T : Matrix I (V × J) ℝ) (U : J → Tape I (n+1) → ℝ) (j l : J) :=
  ∑ i, ∑ k, Exchange.swap (Exchange.slices T) j l i k *
    ((fun x => U j (Match.cons i x)) ⬝ᵥ (fun x => U l (Match.cons k x)))

theorem headPair_eq (T : Matrix I (V × J) ℝ)
    {U : J → Tape I (n+1) → ℝ} (hu : ∀ j, Invariant (U j)) (a : Fin (n+1)) :
    Exchange.crossed (fun _ => Exchange.slices T) a
      (fun p : J × Tape I (n+1) => U p.1 p.2) = ∑ j, ∑ l, headPair T U j l := by
  rw [Exchange.crossed_form,Exchange.middle]
  refine sum_congr rfl fun j _ => ?_
  rw [Exchange.join_mul,dotProduct_sum]
  exact sum_congr rfl fun l _ => site_dot (hu j) (hu l) _ a

theorem slice_bounds (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) : Exchange.Bounds (Exchange.slices T) δ where
  nn := hδ
  direct := fun x => by
    rw [Exchange.slices_left]
    simpa only [one_mul] using ht.transp zero_le_one x
  rotated := fun x => by
    rw [Exchange.slices_right]
    exact hr.transp (sq_nonneg _) x

theorem headPair_le (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) {U : J → Tape I (n+1) → ℝ} (hu : ∀ j, Invariant (U j)) :
    ((n:ℝ)+1) * (∑ j, ∑ l, headPair T U j l) ≤
      (1+((n:ℝ)+1)*δ) * ∑ j, en (U j) := by
  have h := Exchange.local_bound (fun _ : Fin (n+1) => slice_bounds ht hr hδ)
    (fun p : J × Tape I (n+1) => U p.1 p.2)
  rw [en_prod] at h
  simpa only [headPair_eq T hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] using (le_abs_self _).trans h

end LogRank.Square.Fast.Brook
