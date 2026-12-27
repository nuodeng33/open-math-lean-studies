module

public import LogRank.FullDeficit

/-! A trace estimate restricted to a set of rows. The set need not
retain any fixed fraction of the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset Matrix ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {b : Bool}
    {K l p : ℕ} {e : ℝ}

theorem Calibrated.subset [Nonempty X] [Nonempty Y] (h : Calibrated f b K p e)
    (hk : 8 ≤ K) (hp : 0 < p) (T : Finset Y) (A : Finset X) :
    (∑ x ∈ A, |gap f b K e T x|^p) ≤ Fintype.card X*(32:ℝ)^p := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => pow_nonneg (abs_nonneg _) p)).trans
  have hd := h.bound hp (A := univ) (by rw [card_univ]; omega)
    (fun x _ => le_trans (by norm_num : (-4:ℝ) ≤ -1) (h.full (by omega) hp x)) T
  rwa [card_univ] at hd

theorem Calibrated.subrank [Nonempty X] [Nonempty Y] (h : Calibrated f b K (l*2) e)
    (hk : 8 ≤ K) (hl : 0 < l) {A : Finset X} (ha : A.Nonempty) :
    (A.card:ℝ)*((K:ℝ)/4)^(l*2) ≤
      (witness f b K e A l).rank * (Fintype.card X*(32:ℝ)^(l*2)) := by
  have hp : 0 < l*2 := by omega
  let _ := ha.to_subtype
  let M := witness f b K e A l
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hd (x : ↥A) : ((K:ℝ)/4)^l ≤ M x x :=
    pow_le_pow_left₀ (by positivity) (h.diag hk x.val
      (le_trans (by norm_num : (-4:ℝ) ≤ -1) (h.full (by omega) hp x.val))) l
  let v := Fintype.card X*(32:ℝ)^(l*2)/A.card
  have hh (j : ↥A) : (∑ i, M i j ^ 2) ≤ Fintype.card ↥A*v := by
    unfold v
    rw [Fintype.card_coe,mul_div_cancel₀ _ hn.ne']
    apply le_trans _ (h.subset hk hp (agree f b j.val) A)
    rw [← sum_attach A,attach_eq_univ]
    apply sum_le_sum
    intro i _
    change (_^l)^2 ≤ |gap f b K e (agree f b j.val) i.val|^(l*2)
    rw [pow_mul,← abs_pow,sq_abs]
  have hh' := force M (by positivity) hd hh
  unfold v at hh'
  rw [← mul_div_assoc,le_div_iff₀ hn] at hh'
  rwa [mul_comm (A.card:ℝ),pow_mul ((K:ℝ)/4)]

end LogRank.Correlation
