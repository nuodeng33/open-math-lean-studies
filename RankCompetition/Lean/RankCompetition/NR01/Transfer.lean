module

public import RankCompetition.NR01.TransferProfile
public import RankCompetition.NR01.TransferSlack

/-! Direct bounds for unrestricted nonnegative rank obtained from the
unit-cell product inequality. The logarithmic error term is explicit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


variable {n r : ℕ} {M C : ℝ}

lemma cumulative_cost (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hC : CellBound C) (hf : Factors (slack n) r) :
    ∑ i : Fin n, ∑ j : Fin n, normalized n i j * weight M (gap i j) ≤
      r * (n * (C * inflation M + 4 * cutoff n M)) := by
  obtain ⟨u, v, hu, hv, he⟩ := hf
  let U (k : Fin r) (i : Fin n) := normal n * u i k
  have hU (k : Fin r) (i : Fin n) : 0 ≤ U k i :=
    mul_nonneg (normal_nonneg _) (hu _ _)
  have hsum (i j : Fin n) : normalized n i j = ∑ k, U k i * v k j := by
    unfold normalized U
    rw [he, mul_sum]
    simp only [mul_assoc]
  have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  have hb (k : Fin r) (i j : Fin n) : U k i * v k j ≤ gap i j ^ 2 := by
    refine le_trans ?_ (normalized_upper hn' i j)
    rw [hsum]
    exact Finset.single_le_sum (f := fun l => U l i * v l j)
      (fun l _ => mul_nonneg (hU l i) (hv l j)) (mem_univ _)
  calc
    _ = ∑ k, term M (U k) (v k) := by
      simp_rw [hsum, sum_mul]
      unfold term
      rw [Finset.sum_comm (s := univ) (t := univ) (f := fun (k : Fin r) (i : Fin n) =>
        ∑ j : Fin n, U k i * v k j * weight M (gap i j))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      have e := Finset.sum_le_sum (s := univ) fun k (_ : k ∈ (univ : Finset (Fin r))) =>
        cost hM hn (hU k) (hv k) (hb k) hC
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using e

theorem finite_transfer (hC : CellBound C) (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hf : Factors (slack n) r) :
    2*log n - 4 - log 2 - π^2 - 2*log (M+1) ≤
      r * (C * inflation M + 4 * cutoff n M) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have h := (slack_lower hM (show 0 < n by exact_mod_cast hn')).trans
    (cumulative_cost hM hn hC hf)
  rw [mul_left_comm (r:ℝ) (n:ℝ)] at h
  exact (mul_le_mul_iff_right₀ hn').mp h

lemma inflation_le (hM : 2 ≤ M) : inflation M ≤ 1 + 30 / M := by
  have hm : 0 < M := by linarith
  have hp := reduction_pos hM
  unfold inflation
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  set z := 1/M
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hM
  rw [show 30/M=30*z by unfold z; ring, show reduction M=1-z by rfl]
  have he : 0 ≤ z * (25 - 62*z + 29*z^2) := by
    apply mul_nonneg hz.le
    nlinarith [sq_nonneg (z-1/2)]
  linarith only [he]

def scale (n : ℕ) := log n * √(log n)

lemma scale_lower (hn : 16 ≤ log n) : log n ≤ scale n := by
  have hl : 0 < log n := by linarith
  have h : 1 ≤ √(log n) := by
    nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg (log n)]
  exact le_mul_of_one_le_right hl.le h

lemma scale_upper (hn : 16 ≤ log n) : scale n ≤ (n:ℝ) := by
  have hpos : 0 < (n:ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg (α := ℝ) n)
    rw [h0, Real.log_zero] at hn
    norm_num at hn
  have hl : 0 < log n := by linarith
  have h₁ : √(log n) ≤ log n/4 := by
    nlinarith [Real.sq_sqrt hl.le, mul_nonneg hl.le (show 0 ≤ log n-16 by linarith)]
  have h₂ : log n/2 ≤ exp (log n/2) := by
    linarith [Real.add_one_le_exp (log n/2)]
  have he := pow_le_pow_left₀ (half_pos hl).le h₂ 2
  rw [sq, sq] at he
  rw [← Real.exp_add, add_halves, Real.exp_log hpos] at he
  unfold scale
  nlinarith [mul_le_mul_of_nonneg_left h₁ hl.le]

lemma scale_log (hn : 16 ≤ log n) :
    2 * log (scale n + 1) ≤ 2 * log 2 + 3 * log (log n) := by
  have hl : 0 < log n := by linarith
  have hi := scale_lower hn
  have hs : 0 < scale n := by linarith
  have h := Real.log_le_log (show 0 < scale n+1 by linarith)
    (show scale n+1 ≤ 2*scale n by linarith)
  rw [Real.log_mul (by norm_num) hs.ne'] at h
  have e : log (scale n) = log (log n) + log (log n) / 2 := by
    unfold scale
    rw [Real.log_mul hl.ne' (Real.sqrt_pos.2 hl).ne', Real.log_sqrt hl.le]
  linarith

lemma scale_cutoff (hn : 16 ≤ log n) :
    cutoff n (scale n) ≤ 40/log n := by
  have hl : 0 < log n := by linarith
  have hs : √(1+log n) ≤ 2*√(log n) := by
    nlinarith [Real.sq_sqrt hl.le, Real.sq_sqrt (show 0 ≤ 1+log n by linarith),
      Real.sqrt_nonneg (1+log (n:ℝ)), Real.sqrt_nonneg (log n)]
  unfold cutoff scale
  rw [div_le_div_iff₀ (by positivity) hl]
  nlinarith [mul_le_mul_of_nonneg_right hs hl.le]

lemma scale_factor (hn : 16 ≤ log n) (hc : 0 < C) :
    C * inflation (scale n) + 4 * cutoff n (scale n) ≤
      C + (30*C+160) / log n := by
  have hl : 0 < log n := by linarith
  have hi := scale_lower hn
  have h₁ : inflation (scale n) ≤ 1 + 30 / log n :=
    (inflation_le (by linarith : 2 ≤ scale n)).trans
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hl hi) _)
  have e := add_le_add (mul_le_mul_of_nonneg_left h₁ hc.le)
    (mul_le_mul_of_nonneg_left (scale_cutoff hn) (by norm_num : (0:ℝ) ≤ 4))
  exact e.trans_eq (by ring)

def offset (C : ℝ) := (64 + 3 * log 2 + π^2 + 320/C)/C

/-- The leading coefficient and an explicit logarithmic correction, with no
restrictions on the two matrices of a nonnegative factorization. -/
theorem effective_transfer (hC : CellBound C) (hc : 0 < C) (hn : 16 ≤ log n)
    (hf : Factors (slack n) r) :
    (2/C) * (log n - (3/2)*log (log n)) - offset C ≤ r := by
  have hl : 0 < log n := by linarith
  have hi := scale_lower hn
  have ht := (finite_transfer hC (by linarith : 2 ≤ scale n) (scale_upper hn) hf).trans
    (mul_le_mul_of_nonneg_left (scale_factor hn hc) (Nat.cast_nonneg r))
  have he : 2*log n - 4 - 3*log 2 - π^2 - 3*log (log n) ≤
      (r:ℝ) * (C + (30*C+160)/log n) := by
    linarith only [ht,scale_log hn]
  have bound : 2*log n - 3*log (log n) - (64 + 3*log 2 + π^2 + 320/C) ≤ r*C := by
    rcases le_total (2*log n) (r*C) with hb | hb
    · have hh : 0 < 320/C := by positivity
      linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
        Real.log_nonneg (show 1 ≤ log n by linarith), sq_nonneg π]
    · have e := (div_le_div_of_nonneg_right ((le_div_iff₀ hc).mpr hb) hl.le)
      have e' := mul_le_mul_of_nonneg_right e (show 0 ≤ 30*C+160 by positivity)
      have eu : 2 * log n / C / log n * (30*C+160) = 60+320/C := by field_simp; ring
      rw [eu] at e'
      rw [mul_add, show (r:ℝ)*((30*C+160)/log n)=r/log n*(30*C+160) by ring] at he
      linarith only [he,e']
  unfold offset
  convert (div_le_iff₀ hc).mpr bound using 1
  ring

end RankCompetition.NR01.Transfer
