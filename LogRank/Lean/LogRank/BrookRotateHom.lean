module

public import LogRank.BrookRotatePair
public import LogRank.BrookWick

/-! The no-contraction term costs one plus the degree times the rotated norm. -/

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

theorem current_hom_eq (T : Matrix I (V × J) ℝ) {U : J → Tape I (n+1) → ℝ}
    (hu : ∀ j, Invariant (U j)) (hn : n+1 ≤ d) :
    current d T (fun j => poly (U j)) =
      ((n+1).factorial:ℝ) * (((n:ℝ)+1) * ∑ j, ∑ l, headPair T U j l) := by
  simp only [current,stream_pair,headPair,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [part_poly i (hu j),part_poly k (hu l),
    show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by simp,
    bracket_smul_left,bracket_smul_right,
    bracket_poly (by omega) (inv_cons (hu j) i) (inv_cons (hu l) k),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem current_form_le (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) {X : J → FieldOf I} (hx : ∀ j, Form n (X j)) (hn : n ≤ d) :
    current d T X ≤ (1+(n:ℝ)*δ) * vsq d X := by
  cases n with
  | zero =>
    have he : current d T X = 0 := by
      simp only [current,stream_const _ _ _ (hx _),bracket_zero_left,sum_const_zero]
    rw [he]
    exact mul_nonneg (by simp) (vsq_nn _)
  | succ n =>
    choose U hu he using fun j => (hx j).rep
    have h : X = fun j => poly (U j) := (funext he).symm
    rw [h,current_hom_eq T hu hn,vsq]
    refine (mul_le_mul_of_nonneg_left (headPair_le ht hr hδ hu)
      (by positivity : 0 ≤ ((n+1).factorial:ℝ))).trans_eq ?_
    simp only [poly_pair hn _ (hu _),← Finset.mul_sum,Nat.cast_add,Nat.cast_one]
    exact mul_left_comm ..

end LogRank.Square.Fast.Brook
