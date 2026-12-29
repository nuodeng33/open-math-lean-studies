module

public import LogRank.BlockQuadCosts

/-! The recursive witness has bounded mean squared norm after logarithmically many blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockQuad

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable {u : I → ℝ} {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

theorem Price.sum (h : Price R D l) (hl : 0 ≤ l)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 16*ρ*l ≤ 1)
    (hs : 0 < s) (n : ℕ) (hn : (n:ℝ) ≤ s)
    {Y : Type} [Fintype Y] {B : Y → I → ℝ} {t : ℝ} (H : Upper B t) (ht : 0 ≤ t) :
    ∑ y, charge s ρ R D n (B y) ≤ t*(1+(Fintype.card I:ℝ)/2^n) := by
  induction n generalizing Y t with
  | zero =>
    simp only [charge,← mul_sum,pow_zero,div_one]
    exact (mul_le_of_le_one_left
      (sum_nonneg fun _ _ => Angle.nn _) hr').trans
        (H.start.trans (mul_le_mul_of_nonneg_left (by linarith) ht))
  | succ n ih =>
    have hv : (n:ℝ) ≤ s := by push_cast at hn; linarith only [hn]
    have hb := ih hv (H.next ht h) (mul_nonneg ht hl)
    rw [Fintype.sum_prod_type] at hb
    simp only [charge,← mul_sum,sum_add_distrib]
    have hu := (H.fee R).trans (mul_le_mul_of_nonneg_left h.1 ht)
    have ho := exp_cap (n := n+1) hs hn
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right ho
        (sum_nonneg fun _ _ => Angle.nn _)) le_rfl) (by positivity : 0 ≤ 2*ρ))
    refine (total (by positivity) ht hr hc hu hb).trans_eq ?_
    rw [pow_succ]
    ring

end LogRank.BlockQuad
