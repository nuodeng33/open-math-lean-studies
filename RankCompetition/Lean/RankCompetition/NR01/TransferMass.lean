module

public import RankCompetition.NR01.TransferWindow

/-! The two marginals of a single rank-one term cannot both be large
at nearby positions. This supplies an admissible taper without an
assumption on the relative sizes of the two factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


variable {n : ℕ} {M : ℝ} {u v : Fin n → ℝ}

def row (M : ℝ) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, u i * v j * weight M (gap i j)

def col (M : ℝ) (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, u i * v j * weight M (gap i j)

def cutoff (n : ℕ) (M : ℝ) : ℝ := 20 * √(1 + log n) / M

lemma cutoff_pos (hn : 2 ≤ (n:ℝ)) (hM : 2 ≤ M) : 0 < cutoff n M := by
  have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by linarith)
  unfold cutoff
  positivity

lemma row_nonneg (hM : 2 ≤ M) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    0 ≤ row M u v i :=
  sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu _) (hv _)) (weight_nonneg (by linarith) _)

lemma col_nonneg (hM : 2 ≤ M) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (j : Fin n) :
    0 ≤ col M u v j :=
  sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hu _) (hv _)) (weight_nonneg (by linarith) _)

lemma harmonic_nonneg (hM : 2 ≤ M) (x : ℝ) : 0 ≤ harmonic M x := by
  rw [← harmonic_eq]
  exact mul_nonneg (sq_nonneg _) (weight_nonneg (by linarith) _)

lemma crossed_term (hM : 2 ≤ M) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i * v j ≤ (gap i j)^2) (i j k l : Fin n) :
    u i * v l * weight M (gap i l) * (u k * v j * weight M (gap k j)) ≤
      3 * (gap i j)^2 *
        (harmonic M (gap i l) * weight M (gap k j) +
         weight M (gap i l) * harmonic M (gap k j) +
         (gap i j)^2 * weight M (gap i l) * weight M (gap k j)) := by
  have hs : gap k l ^ 2 ≤ 3 * (gap i l ^ 2 + gap k j ^ 2 + gap i j ^ 2) := by
    refine (pow_le_pow_left₀ (gap_nonneg _ _) (gap_triangle i j k l) 2).trans ?_
    nlinarith [sq_nonneg (gap i l - gap i j), sq_nonneg (gap i l - gap k j),
      sq_nonneg (gap i j - gap k j)]
  have h := mul_le_mul (hp i j) ((hp k l).trans hs)
    (mul_nonneg (hu k) (hv l)) (sq_nonneg _)
  have e := mul_le_mul_of_nonneg_right h
    (mul_nonneg (weight_nonneg (show 0 < M by linarith) (gap i l))
      (weight_nonneg (show 0 < M by linarith) (gap k j)))
  rw [← harmonic_eq, ← harmonic_eq]
  linarith only [e]

lemma sum_cross (hM : 2 ≤ M) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i * v j ≤ (gap i j)^2) (i j : Fin n) :
    row M u v i * col M u v j ≤
      3 * (gap i j)^2 *
        ((∑ l : Fin n, harmonic M (gap i l)) * (∑ k : Fin n, weight M (gap k j)) +
         (∑ l : Fin n, weight M (gap i l)) * (∑ k : Fin n, harmonic M (gap k j)) +
         (gap i j)^2 * (∑ l : Fin n, weight M (gap i l)) *
           (∑ k : Fin n, weight M (gap k j))) := by
  unfold row col
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ l : Fin n, ∑ k : Fin n,
        3 * (gap i j)^2 *
          (harmonic M (gap i l) * weight M (gap k j) +
           weight M (gap i l) * harmonic M (gap k j) +
           (gap i j)^2 * weight M (gap i l) * weight M (gap k j)) := by
      refine sum_le_sum fun l _ => ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun k _ => crossed_term hM hu hv hp i j k l
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

lemma small_product (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i * v j ≤ (gap i j)^2)
    (i j : Fin n) (hg : gap i j ≤ M) :
    row M u v i * col M u v j ≤ (gap i j * cutoff n M)^2 := by
  have hL := Real.log_nonneg (show 1 ≤ (n:ℝ) by linarith)
  have hM0 : 0 < M := by linarith
  have hh := Finset.sum_nonneg (s := Finset.univ) fun k : Fin n =>
    fun _ => harmonic_nonneg hM (gap k j)
  have hw := Finset.sum_nonneg (s := Finset.univ) fun k : Fin n =>
    fun _ => weight_nonneg hM0 (gap k j)
  have h₁ := mul_le_mul (row_harmonic_bound hM hn i) (col_cube_bound hM j) hw
    (by positivity)
  have h₂ := mul_le_mul (row_cube_bound hM i) (col_harmonic_bound hM hn j) hh
    (by positivity)
  have h₃ := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (gap_nonneg _ _) hg 2)
    (row_cube_bound hM i) (Finset.sum_nonneg fun _ _ => weight_nonneg hM0 _) (sq_nonneg _))
    (col_cube_bound hM j) hw (by positivity)
  refine (sum_cross hM hu hv hp i j).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (by positivity : 0 ≤ 3 * gap i j ^ 2)).trans ?_
  unfold cutoff
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+log (n:ℝ))]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (gap i j)) hL]

def taper (c s : ℝ) : ℝ := if 0 < s then max 0 (1 - c/s) else 0

lemma taper_nonneg (c s : ℝ) : 0 ≤ taper c s := by
  unfold taper
  split
  · exact le_max_left _ _
  · rfl

lemma taper_le_one {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : taper c s ≤ 1 := by
  unfold taper
  split
  · exact max_le zero_le_one (sub_le_self _ (by positivity))
  · exact zero_le_one

lemma taper_loss {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    s * (1 - taper c s ^ 2) ≤ 2*c := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    simp [hc]
  have hl : 1-c/s ≤ taper c s := by
    rw [taper, ite_eq_left h]
    exact le_max_right _ _
  have h₁ : s * (1 - taper c s) ≤ c := by
    have e : 1 - taper c s ≤ c/s := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ h).mp e
  nlinarith [mul_nonneg hs (sq_nonneg (1-taper c s))]

lemma taper_le_gap {c s d : ℝ} (hd : 0 ≤ d) (h : s ≤ d*c) :
    d * taper c s ≤ max 0 (d-1) := by
  unfold taper
  split
  next hs =>
    rw [mul_max_of_nonneg _ _ hd, mul_zero]
    refine max_le_max le_rfl ?_
    rw [mul_sub, mul_one]
    have ht : 1 ≤ d*(c/s) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hs).mpr (by linarith)
    linarith
  · rw [mul_zero]
    exact le_max_left _ _

end RankCompetition.NR01.Transfer
