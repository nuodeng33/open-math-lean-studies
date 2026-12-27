module

public import LogRank.DeficitSpace

/-! If every large cut retains sufficient error, the actual
dimension in degree l must exceed the trial power B^(2*l). -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset Matrix ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {K p l B : ℕ} {e : ℝ}

theorem Calibrated.lower (h : Calibrated f b K (l*2) e) (hk : 8 ≤ K)
    (hl : 0 < l) :
    ((K:ℝ)/4)^(l*2) ≤ hilbert f l*(32:ℝ)^(l*2) := by
  have hp : 0 < l*2 := by omega
  obtain ⟨A,ha,hg⟩ := h.many hp
  have hA := Fintype.card_pos (α := X)
  let _ := (card_pos.mp (show 0 < A.card by omega)).to_subtype
  let M := witness f b K e A l
  have hd (x : ↥A) : ((K:ℝ)/4)^l ≤ M x x :=
    pow_le_pow_left₀ (by positivity) (h.diag hk x.val (hg _ x.property)) l
  have hh (j : ↥A) : (∑ i, M i j ^ 2) ≤ Fintype.card ↥A*(32:ℝ)^(l*2) := by
    rw [Fintype.card_coe]
    apply le_trans _ (h.bound hp ha hg (agree f b j.val))
    rw [← sum_attach A,attach_eq_univ]
    apply sum_le_sum
    intro i _
    change (_^l)^2 ≤ |gap f b K e (agree f b j.val) i.val|^(l*2)
    rw [pow_mul,← abs_pow,sq_abs]
  rw [pow_mul ((K:ℝ)/4)]
  apply (force M (by positivity) hd hh).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (witness_rank _ _)) (by positivity)

theorem Calibrated.exceeds (h : Calibrated f b (256*B) (l*2) e) (hb : 0 < B)
    (hl : 0 < l) : B^(l*2) < hilbert f l := by
  have he := h.lower (by omega) hl
  have ht : (B:ℝ)^(l*2) * 32^(l*2) < hilbert f l*(32:ℝ)^(l*2) := by
    apply lt_of_lt_of_le _ he
    rw [← mul_pow]
    apply pow_lt_pow_left₀ _ (by positivity) (by omega)
    push_cast
    linarith only [(show 0 < (B:ℝ) by positivity)]
  exact_mod_cast lt_of_mul_lt_mul_right ht (by positivity)

end LogRank.Correlation
