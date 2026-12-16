import ParityNoTop

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real
variable {U : Hidden}

theorem blank_top_gate (ht : NoTop U) : U.1+U.2.2*827 ≤ 0 := by
  let t : Site := (⟨0,by decide⟩,⟨0,by decide⟩)
  have h := ht t (by decide)
  simp only [g,gate,x,show p t=0 by decide,show c t=827 by decide,Nat.cast_zero,mul_zero,add_zero] at h
  exact_mod_cast h

theorem blank_cap (ht : NoTop U) (hp : U.2.1 ≤ 0) (i : Site) :
    g U i ≤ U.1/827*i.1.val := by
  have hc : (c i:ℝ) + i.1.val = 827 := by
    have h := i.1.isLt
    change (↑(L-i.1.val):ℝ)+i.1.val=827
    rw [Nat.cast_sub h.le]
    norm_num [L]
  have hq := mul_nonpos_of_nonpos_of_nonneg (blank_top_gate ht) (Nat.cast_nonneg (α:=ℝ) (c i))
  have hv := mul_nonpos_of_nonpos_of_nonneg hp (Nat.cast_nonneg (α:=ℝ) (p i))
  unfold g gate x
  dsimp only
  linarith only [hq,hv,congrArg (fun t => U.1*t) hc]

theorem blank_price (ht : NoTop U) (hp : U.2.1 ≤ 0) (hl : ∃ i : Site, 0 < g U i) :
    0 < U.1 := by
  obtain ⟨i,hi⟩ := hl
  by_contra! h
  exact hi.not_ge ((blank_cap ht hp i).trans
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h (by norm_num))
      (Nat.cast_nonneg _)))

theorem blank_term (ht : NoTop U) (hp : U.2.1 ≤ 0) (hb : 0 < U.1) (i : Site) :
    weight eps i * max (g U i) 0 ^ 2 ≤
      eps/827^2 * (U.1/827)^2 * (i.1.val:ℝ)^2 := by
  by_cases hc : c i = L
  · rw [max_eq_right (ht i hc)]
    have h := input.2.2.1
    rw [zero_pow (by decide : 2≠0),mul_zero]
    positivity
  rw [off_top_weight hc,show (L:ℝ)=827 by norm_num [L],mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (blank_cap ht hp i) (by positivity)) 2) (div_nonneg input.2.2.1.le (sq_nonneg _))

theorem row_square_bound (n : ℕ) : 3*(∑ i ∈ range n, (i:ℝ)^2) ≤ (n:ℝ)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem blank_square_bound :
    (∑ i : Site, (i.1.val:ℝ)^2) ≤ 827^4/3 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2)]
  have hh := row_square_bound L
  rw [show (L:ℝ)=827 by norm_num [L]] at hh ⊢
  linarith only [hh]

theorem blank_curvature (ht : NoTop U) (hp : U.2.1 ≤ 0) (hl : ∃ i : Site, 0 < g U i) :
    (∑ i : Site, weight eps i * max (g U i) 0 ^ 2) ≤ eps*size U/3 := by
  have hb := blank_price ht hp hl
  apply le_trans (sum_le_sum (fun i _ => blank_term ht hp hb i))
  rw [←mul_sum]
  have he := input.2.2.1
  have hs : U.1^2 ≤ size U := by unfold size; linarith [sq_nonneg U.2.1,sq_nonneg U.2.2]
  linarith only [mul_le_mul_of_nonneg_left blank_square_bound
    (by positivity : 0 ≤ eps/827^2*(U.1/827)^2), mul_le_mul_of_nonneg_left hs he.le]

theorem blank_expensive {η : ℝ} (he : 0 < η) (ht : NoTop U) (hb : balanced U)
    (hl : ∃ i : Site, 0 < g U i) (hv : 0 ≤ gate U (probe L)) (hq : 1 < limitQ η U) :
    47/η < size U := by
  have hh := blank_curvature ht (no_top_price ht hb hl hv) hl
  rw [div_lt_iff₀ he]
  apply lt_of_mul_lt_mul_left _ input.2.2.1.le
  unfold limitQ at hq
  linarith only [mul_le_mul_of_nonneg_left hh he.le,hq,show 47*eps < 12 by norm_num [eps]]

end MAIS.CoinLine.Parity
