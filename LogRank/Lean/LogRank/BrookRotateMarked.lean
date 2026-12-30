module

public import LogRank.BrookRotateMass
public import LogRank.BrookRotateOrth

/-! The active-site charge equals the gradient energy on the output support. -/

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

variable {s : Finset I}

theorem sqMean_part_poly {U : Tape I (n+1) → ℝ} (hu : Invariant U)
    (hn : n ≤ d) (i : I) :
    sqMean d (part i (poly U)) = ((n+1).factorial:ℝ) *
      (((n:ℝ)+1) * en (fun x => U (Match.cons i x))) := by
  rw [← bracket_self,part_poly i hu,
    show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by simp,
    bracket_smul_left,bracket_smul_right,bracket_self,poly_pair hn _ (inv_cons hu i),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem current_form_support (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) (hs : RowSupport T s)
    {X : J → FieldOf I} (hx : ∀ j, Form n (X j)) (hn : n ≤ d) :
    current d T X ≤ vsq d X + δ * ∑ j, ∑ i ∈ s, sqMean d (part i (X j)) := by
  cases n with
  | zero =>
    have he : current d T X = 0 := by
      simp only [current,stream_const _ _ _ (hx _),bracket_zero_left,sum_const_zero]
    rw [he]
    exact add_nonneg (vsq_nn _)
      (mul_nonneg hδ (sum_nonneg fun j _ => sum_nonneg fun i _ => sqMean_nn _))
  | succ n =>
    choose U hu he using fun j => (hx j).rep
    have h : X = fun j => poly (U j) := (funext he).symm
    rw [h,current_hom_eq T hu hn,vsq]
    refine (mul_le_mul_of_nonneg_left (headPair_support ht hr hδ hs hu)
      (by positivity : 0 ≤ ((n+1).factorial:ℝ))).trans_eq ?_
    have hn' : n ≤ d := by omega
    simp only [poly_pair hn _ (hu _),sqMean_part_poly (hu _) hn',← Finset.mul_sum]
    ring

end LogRank.Square.Fast.Brook
