module

public import LogRank.ExchangePrices

/-! A logarithmic gap gives a linear estimate for the shared letters of the actual filters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {d : ℕ} {H P : Op Z d} {v : Key Z d → ℝ} {s t : ℝ}

def pair (v : Key Z d → ℝ) (i l : ℕ) :=
  normalized (stage v i) (stage v (i+l))

theorem gap (v : Key Z d → ℝ) (i l : ℕ) :
    Bounds (pair v i l) (amp l)⁻¹ := by
  apply normalized_bound (stage_probe v i) (stage_shrink v (i+l)) (inv_pos.mpr (amp_pos l)).le
  have h : amp (i+l) = amp i * amp l := by rw [amp,wt,pow_add,mul_pow]; rfl
  rw [reg,h,mul_pow,mul_inv,inv_pow]
  have h0 := amp_pos i
  exact le_of_eq (by field_simp)

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    {p : Inputs A B (Key Z d) (Key Z d) → ℝ}

theorem variable_gaps (v : Key Z d → ℝ) (i l : A → ℕ) (hp : SymInput p) :
    energy (fun a => pair v (i a) (l a)) p ≤
      ((Fintype.card A:ℝ) + Fintype.card B * (1+∑ a, (amp (l a))⁻¹)) * en p :=
  variable_bound (fun a => gap v (i a) (l a)) hp

theorem common_gap (v : Key Z d → ℝ) (i l : ℕ) (hp : SymInput p)
    (h : (Fintype.card A:ℝ) ≤ 16^l) :
    energy (fun _ => pair v i l) p ≤
      (Fintype.card A + 2 * (Fintype.card B:ℝ)) * en p := by
  refine linear_bound (fun _ => gap v i l) ?_ hp
  rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (amp_pos _)]
  rw [amp,wt,← pow_mul,Nat.mul_comm l 2,pow_mul,show (4:ℝ)^2=16 by norm_num]
  exact h

end LogRank.Exchange
