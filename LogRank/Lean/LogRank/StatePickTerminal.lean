module

public import LogRank.StatePickGaussian
public import LogRank.TunedResult

/-! Use the final one-sided fits on the full input sets. No upper limit on their sizes is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

variable {w : X → Z → ℝ} {P : X → Finset Y}

omit [Fintype X] in
theorem every_row [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (ht : Counts b j (fun _ => univ) P) (i : X) :
    Fintype.card Y ≤ 2^(b^1029)*(P i).card := by
  have h := (ht i).2.2
  rw [card_univ] at h
  have he := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ b by exact_mod_cast hj)
    (by positivity : 0 ≤ (b:ℝ)^1027)).trans_eq (pow_succ' _ 1027).symm
  have hx := h.trans (he.trans (budget_log hb (by decide : 1028+1 ≤ 1029)))
  have hp : 0 < ((P i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [Real.log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hx
  exact_mod_cast hx

omit [Fintype Y] in
theorem terminal (hb : 32 ≤ b) (hf : k ≤ b) (hc : C ≤ b)
    (hh : Fitted f w P b 10 k C) :
    ∃ z : Matrix X X ℝ, (∀ i, z i ⬝ᵥ z i ≤ 1) ∧
      z.rank ≤ 2^(320*b^1177) ∧ Tests f z P 2 := by
  have h₂ : 2 ≤ b := by omega
  have h₀ : 0 < b^22 := by positivity
  let e := Fintype.equivFin Z
  let v := relabel e ((b:ℝ) • w)
  refine masks (w := v) h₀ (d := 160*b^1174) (by positivity) ?_ ?_
    (fun x y hy => mask_bound (hh.2.2 x y hy) e h₂ hf)
  · intro x
    unfold v
    rw [← en,relabel_en,Pi.smul_apply,Square.en_factor]
    push_cast
    have ht := mul_le_mul_of_nonneg_left (hh.2.1 x)
      (by positivity : 0 ≤ 160*(b:ℝ)^22*(b:ℝ)^2)
    rw [← mul_assoc (160 * _) ((b:ℝ)^2)]
    exact ht.trans_eq (by ring)
  rw [Fintype.card_fin]
  have hu := width_to_cap h₂ hc hh.1
  have hi : Fintype.card Z + 1 ≤ 2^(2*b^3) :=
    (lt_two_height _).le.trans (Nat.pow_le_pow_right (by decide)
      (by have := cap_height hu; have := high hb 3 (by decide);omega))
  exact (Nat.pow_le_pow_left hi _).trans_eq (by rw [← pow_mul];congr 1;ring)

end LogRank.StatePick
