module

public import RankCompetition.NR01.TransferMass

/-! Every nonnegative product dominated by the normalized polygon slack
can be tapered into two admissible unit-cell profiles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


variable {n : ℕ} {M C : ℝ} {u v : Fin n → ℝ}

def reduction (M : ℝ) := 1 - 1/M
def inflation (M : ℝ) := (1 + 1/M)^3 / reduction M ^ 2

lemma reduction_pos (hM : 2 ≤ M) : 0 < reduction M := by
  unfold reduction
  have hp : 0 < M := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))

lemma reduction_le (hM : 2 ≤ M) : reduction M ≤ 1 :=
  sub_le_self _ (one_div_nonneg.mpr (by linarith))

lemma tapered_distance {a b d c : ℝ} (hM : 2 ≤ M) (hc : 0 < c)
    (hd : 0 ≤ d)
    (hp : d ≤ M → a*b ≤ (d*c)^2) :
    d * reduction M * taper c a * taper c b ≤ max 0 (d-1) := by
  have hs := reduction_pos hM
  have ht₁ := taper_nonneg c a
  have ht₂ := taper_nonneg c b
  have he₁ := taper_le_one hc.le a
  have he₂ := taper_le_one hc.le b
  rcases le_total M d with h | h
  · have h₁ : 1 ≤ d/M := (le_div_iff₀ (by linarith : 0 < M)).mpr (by linarith)
    have h₂ : d * reduction M ≤ d-1 := by
      unfold reduction
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
      linarith
    exact le_trans (mul_le_of_le_one_right (by positivity) he₂)
      ((mul_le_of_le_one_right (by positivity) he₁).trans (h₂.trans (le_max_right _ _)))
  · have h₁ := mul_le_of_le_one_right hd (reduction_le hM)
    rcases le_or_gt a (d*c) with e | e
    · exact le_trans (mul_le_of_le_one_right (by positivity) he₂)
        ((mul_le_mul_of_nonneg_right h₁ ht₁).trans (taper_le_gap hd e))
    · have eb : b ≤ d*c := by
        by_contra! e'
        nlinarith [hp h, mul_pos (sub_pos.mpr e) (sub_pos.mpr e'),
          mul_nonneg (mul_nonneg hd hc.le) (sub_pos.mpr e).le,
          mul_nonneg (mul_nonneg hd hc.le) (sub_pos.mpr e').le]
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) he₁).trans h₁) ht₂).trans
          (taper_le_gap hd eb)

def rowProfile (M : ℝ) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i * taper (cutoff n M) (row M u v i) ^ 2 * reduction M ^ 2

def colProfile (M : ℝ) (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  v j * taper (cutoff n M) (col M u v j) ^ 2

lemma admissible (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i * v j ≤ (gap i j)^2) (i j : Fin n) :
    rowProfile M u v i * colProfile M u v j ≤ (max 0 (gap i j-1))^2 := by
  have h := tapered_distance hM (cutoff_pos (hM.trans hn) hM)
    (gap_nonneg _ _)
    (small_product hM hn hu hv hp i j)
  have hr := reduction_pos hM
  have h' := pow_le_pow_left₀ (mul_nonneg (mul_nonneg
    (mul_nonneg (gap_nonneg i j) hr.le) (taper_nonneg _ _)) (taper_nonneg _ _)) h 2
  refine le_trans ?_ h'
  let P := reduction M * taper (cutoff n M) (row M u v i) *
    taper (cutoff n M) (col M u v j)
  have e := mul_le_mul_of_nonneg_right (hp i j) (sq_nonneg P)
  unfold P at e
  unfold rowProfile colProfile
  linarith only [e]

lemma weight_cmp (hM : 2 ≤ M) {d : ℝ} (hd : 0 ≤ d) :
    weight M d ≤ inflation M * (reduction M ^ 2 * cellCost d) := by
  have hr := reduction_pos hM
  have hP : 0 < M := by linarith
  unfold weight inflation cellCost
  split
  next h =>
    have hpos : 0 < d := by linarith
    have le : d+1 ≤ d*(1+1/M) := by
      have h₀ : 1 ≤ d/M := (le_div_iff₀ hP).mpr (by linarith)
      rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
      linarith
    calc
      _ ≤ (1+1/M)^3 * (1 / (d+1)^3) := by
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        convert pow_le_pow_left₀ (by positivity) le 3 using 1 <;> ring
      _ = _ := by field_simp
  · positivity

lemma error_entry {x c a b d : ℝ} (hM : 2 ≤ M) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hx : 0 ≤ x) :
    x * weight M d ≤
      inflation M * (x * taper c a ^ 2 * reduction M ^ 2 * taper c b ^ 2 * cellCost d) +
      x * weight M d * (1 - taper c a ^ 2) +
      x * weight M d * (1 - taper c b ^ 2) := by
  have wa := weight_nonneg (by linarith : 0 < M) d
  have ha : 0 ≤ 1 - taper c a ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (taper_nonneg _ _) (taper_le_one hc _))
  have hb : 0 ≤ 1 - taper c b ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (taper_nonneg _ _) (taper_le_one hc _))
  have h₁ := mul_nonneg (mul_nonneg hx wa) (mul_nonneg ha hb)
  have h₂ := mul_le_mul_of_nonneg_left (weight_cmp hM hd)
    (show 0 ≤ x * taper c a^2 * taper c b^2 by positivity)
  linarith only [h₁, h₂]

def term (M : ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * v j * weight M (gap i j)

lemma cost (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i * v j ≤ (gap i j)^2) (hC : CellBound C) :
    term M u v ≤ n * (C * inflation M + 4 * cutoff n M) := by
  let c := cutoff n M
  let er (i : Fin n) := 1 - taper c (row M u v i)^2
  let ec (j : Fin n) := 1 - taper c (col M u v j)^2
  have hc : 0 < c := cutoff_pos (hM.trans hn) hM
  have hb := hC n (rowProfile M u v) (colProfile M u v)
    (fun i => by unfold rowProfile; have := hu i; positivity)
    (fun j => by unfold colProfile; have := hv j; positivity)
    (admissible hM hn hu hv hp)
  have hi : 0 ≤ inflation M := by
    unfold inflation
    have : 0 < M := by linarith
    positivity
  have hr : ∑ i, row M u v i * er i ≤ n*(2*c) := by
    have e := sum_le_sum (s := univ) fun i (_hi : i ∈ (univ : Finset (Fin n))) =>
      taper_loss hc.le (row_nonneg hM hu hv i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using e
  have ht : ∑ j, col M u v j * ec j ≤ n*(2*c) := by
    have e := sum_le_sum (s := univ) fun j (_hj : j ∈ (univ : Finset (Fin n))) =>
      taper_loss hc.le (col_nonneg hM hu hv j)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using e
  calc
    term M u v ≤ ∑ i : Fin n, ∑ j : Fin n,
        (inflation M * (rowProfile M u v i * colProfile M u v j * cellCost (gap i j))
         + u i * v j * weight M (gap i j) * er i
         + u i * v j * weight M (gap i j) * ec j) := by
      unfold term
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h := error_entry (a := row M u v i) (b := col M u v j)
        hM (gap_nonneg i j) hc.le (mul_nonneg (hu i) (hv j))
      unfold rowProfile colProfile er ec c at *
      linarith only [h]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have e : ∑ i : Fin n, ∑ j : Fin n, u i * v j * weight M (gap i j) * ec j =
          ∑ j, col M u v j * ec j := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, col]
      rw [e]
      simp only [← Finset.sum_mul]
      unfold row at hr
      unfold c at *
      linarith only [hr, ht, mul_le_mul_of_nonneg_left hb hi]

end RankCompetition.NR01.Transfer
