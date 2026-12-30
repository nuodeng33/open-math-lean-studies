module

public import LogRank.QuadraticScaleFitBudget

/-! Charge each coordinate in proportion to its weight divided by the current threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.WeightToll

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

def toll (B G n : ℕ) : ℝ := (B:ℝ) ^ ((n:ℝ)/G)

def bill (B G : ℕ) (w : Z → ℕ) (z : Z → ℝ) (i : Z) := toll B G (w i) * z i

def grow (B G : ℕ) (w : Z → ℕ) (c : ℝ) (i : Z) := c * toll B (4*G) (w i)

theorem one (hb : 2 ≤ B) (G n : ℕ) : 1 ≤ toll B G n :=
  Real.one_le_rpow (b_one hb) (by positivity)

theorem small (hb : 2 ≤ B) (hn : n ≤ G) (hG : 1 ≤ G) : toll B G n ≤ B := by
  have hg : (0:ℝ) < G := by exact_mod_cast hG
  have h : (n:ℝ)/G ≤ 1 := (div_le_one hg).mpr (by exact_mod_cast hn)
  simpa only [toll,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (b_one hb) h

theorem down (hb : 2 ≤ B) (hG : 1 ≤ G) (n : ℕ) :
    toll B (2*G) n ≤ toll B G n := by
  apply Real.rpow_le_rpow_of_exponent_le (b_one hb)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast (by omega : G ≤ 2*G))

theorem recur (hb : 2 ≤ B) (hG : 1 ≤ G) (n : ℕ) :
    toll B (65536*G) n * toll B (4*G) n ≤ toll B (2*G) n := by
  have hp := b_pos hb
  unfold toll
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (b_one hb)
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem eval_grow (hb : 2 ≤ B) (G : ℕ) (w : Z → ℕ) (c : ℝ) (v : Key Z D) :
    Jet.eval (grow B G w c) v = c^v.val.length * toll B (4*G) (wt w v) := by
  change (v.val.map (grow B G w c)).prod =
    c^v.val.length * toll B (4*G) (v.val.map w).sum
  generalize v.val = l
  induction l with
  | nil => simp [toll]
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,ih,
      grow,pow_succ']
    unfold toll
    rw [Nat.cast_add,add_div,Real.rpow_add (b_pos hb)]
    ring

end LogRank.WeightToll
