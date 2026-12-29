module

public import LogRank.ResilientStop
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Unconditional extraction at a specified length, dispersion parameter and rank floor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}

theorem independent (hr : (commMatrix F).rank = m) :
    Spread (commMatrix F) m g id := by
  have hh : LinearIndependent ℝ (commMatrix F).row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,finrank_span_range_row,hr,
      Fintype.card_fin]
  intro k hk _ e
  have he : LinearIndependent ℝ ((commMatrix F).submatrix (id ∘ e) id).row :=
    hh.comp e e.injective
  rw [he.rank_matrix,Fintype.card_fin]
  omega

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem ample (hr : 2^n ≤ (commMatrix f).rank) (hq : q ≤ 2^n) :
    Present f n g q := by
  obtain ⟨a,e,he⟩ := minor hr
  let S := fun i j => f (a i) (e j)
  refine ⟨a,e,hq.trans he.ge,?_⟩
  change Both S (commMatrix S).rank g
  rw [show (commMatrix S).rank = 2^n from he]
  exact ⟨independent he,independent (F := Function.swap S) ((swap_rank S).trans he)⟩

def limit (n g q : ℕ) := g*n*((n+1)*(g+3))+q

theorem general (hg : 2 ≤ g) (hq : 2 ≤ q) (hm : q ≤ 2^n)
    (hd : limit n g q < detCommComplexity f) : Present f n g q := by
  by_cases h : 2^n ≤ (commMatrix f).rank
  · exact ample h hm
  have hr := lt_of_not_ge h
  rw [matrix_eq] at hr
  have hh : height (commMatrix f).rank ≤ n+1 := by
    rw [matrix_eq,height]
    have ht := Nat.log_mono_right (b := 2) hr.le
    rw [Nat.log_pow (by decide)] at ht
    omega
  have he : fee g n + height (commMatrix f).rank ≤ (n+1)*(g+3) := by
    unfold fee
    rw [show g+3 = g+2+1 by omega,mul_add _ (g+2),mul_one]
    omega
  exact hit (b := n) f hg hq (lt_of_not_ge h).le
    ((lt_of_not_ge h).trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < q)))
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) q).trans_lt hd)

end LogRank.Resilient
