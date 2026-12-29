module

public import LogRank.SwapBasisCore

/-! The terminal linear readout is paid from the same upper frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}

def toll (s ρ : ℝ) (a : X → I → ℝ) (x : X) (D : J → Matrix I I ℝ) :
    ℕ → (I → ℝ) → ℝ
  | 0, v => ρ*(v ⬝ᵥ v)
  | n+1, v => 2*ρ*((1+1/s)^(n+1)*(closeAt a x D v ⬝ᵥ closeAt a x D v) +
        ∑ j, toll s ρ a x D n (D j *ᵥ v))

theorem Budget.sum (h : Budget D l) (ha : a x ⬝ᵥ a x = 1) (hl : 0 ≤ l)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 16*ρ*l ≤ 1)
    (hs : 0 < s) (n : ℕ) (hn : (n:ℝ) ≤ s)
    {Y : Type} [Fintype Y] {B : Y → I → ℝ} {t : ℝ} (H : Upper B t) (ht : 0 ≤ t) :
    ∑ y, toll s ρ a x D n (B y) ≤ t*(1+(Fintype.card I:ℝ)/2^n) := by
  induction n generalizing Y t with
  | zero =>
    simp only [toll,← mul_sum,pow_zero,div_one]
    exact (mul_le_of_le_one_left
      (sum_nonneg fun _ _ => Angle.nn _) hr').trans
        (H.start.trans (mul_le_mul_of_nonneg_left (by linarith) ht))
  | succ n ih =>
    have hv : (n:ℝ) ≤ s := by push_cast at hn; linarith only [hn]
    have hb := ih hv (h.next ht H) (mul_nonneg ht hl)
    rw [Fintype.sum_prod_type] at hb
    simp only [toll,← mul_sum,sum_add_distrib]
    have hu := h.finish ht H ha
    have ho := exp_cap (n := n+1) hs hn
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right ho
        (sum_nonneg fun _ _ => Angle.nn _)) le_rfl) (by positivity : 0 ≤ 2*ρ))
    refine (total (by positivity) ht hr hc hu hb).trans_eq ?_
    rw [pow_succ]
    ring

end LogRank.SwapBasis
