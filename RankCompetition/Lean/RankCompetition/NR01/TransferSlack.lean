module

public import RankCompetition.NR01.TransferWindow

/-! On an ordinary interval the error from replacing the normalized
trigonometric slack by the squared center distance has bounded mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


variable {n : ℕ} {M : ℝ}

def normal (n : ℕ) : ℝ := ((n:ℝ)/π)^2/2

def normalized (n : ℕ) (i j : Fin n) : ℝ := normal n * slack n i j

lemma normal_nonneg (n : ℕ) : 0 ≤ normal n := by
  unfold normal
  positivity

lemma normalized_eq (n : ℕ) (i j : Fin n) :
    normalized n i j = ((n:ℝ)/π)^2 *
      (sin (((i.val:ℝ)+1/2-j.val)*π/n)^2 - sin (π/(2*n))^2) := by
  unfold normalized normal
  rw [slack_eq, Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
    show 2 * (((i.val:ℝ)+1/2-j.val)*π/n) =
      (2 * (i.val:ℝ)+1-2*j.val)*π/n by ring,
    show 2*(π/(2*n))=π/n by ring]
  ring

lemma normalized_upper (hn : 0 < n) (i j : Fin n) :
    normalized n i j ≤ gap i j ^ 2 := by
  rw [normalized_eq, gap, sq_abs]
  have hπ := Real.pi_pos
  calc
    _ ≤ ((n:ℝ)/π)^2 * (((i.val:ℝ)+1/2-j.val)*π/n)^2 := by
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
        Real.sin_sq_le_sq) (sq_nonneg _)
    _ = _ := by field_simp

lemma sin_lower_fourth (x : ℝ) : x^2 - x^4 ≤ sin x ^ 2 := by
  have p : ∀ t : ℝ, 0 ≤ t → t^2-t^4 ≤ sin t ^ 2 := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube ht) ht
    nlinarith [sq_nonneg (sin t-t), sq_nonneg (t^2)]
  rcases le_total 0 x with h | h
  · exact p x h
  · simpa [show (-x)^4=x^4 by ring] using p (-x) (neg_nonneg.mpr h)

lemma normalized_lower (hn : 0 < n) (i j : Fin n) :
    gap i j ^ 2 - 1 - (π^2 / n^2) * gap i j ^ 4 ≤ normalized n i j := by
  have hπ := Real.pi_pos
  rw [normalized_eq]
  set t := (i.val:ℝ)+1/2-j.val
  have e₁ : gap i j^2=t^2 := sq_abs _
  have e₂ : gap i j^4=t^4 := by rw [show (4:ℕ)=2*2 by rfl, pow_mul, e₁, ← pow_mul]
  rw [e₁, e₂]
  calc
    _ ≤ ((n:ℝ)/π)^2 * ((t*π/n)^2 - (t*π/n)^4 - (π/(2*n))^2) := by
      field_simp
      nlinarith [sq_nonneg (n:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (sin_lower_fourth _) Real.sin_sq_le_sq) (sq_nonneg _)

lemma pointwise_error (hM : 2 ≤ M) (hn : 0 < n) (i j : Fin n) :
    harmonic M (gap i j) - weight M (gap i j) - π^2/n ≤
      normalized n i j * weight M (gap i j) := by
  let x := gap i j
  have e : x^4 * weight M x ≤ n := by
    unfold weight
    split
    next h =>
      have hx : 0 < x := by linarith
      rw [show x^4 * (1/x^3)=x by field_simp]
      exact gap_le_n i j
    · simp
  have t := mul_le_mul_of_nonneg_left e (show 0 ≤ π^2/(n:ℝ)^2 by positivity)
  rw [show π^2/(n:ℝ)^2*n=π^2/n by field_simp] at t
  have h := mul_le_mul_of_nonneg_right (normalized_lower hn i j)
    (weight_nonneg (by linarith : 0 < M) (gap i j))
  rw [← harmonic_eq]
  unfold x at t
  linarith only [t,h]

lemma slack_lower (hM : 2 ≤ M) (hn : 0 < n) :
    n * (2*log n - 4 - log 2 - π^2 - 2*log (M+1)) ≤
      ∑ i : Fin n, ∑ j : Fin n, normalized n i j * weight M (gap i j) := by
  have h₁ : ∑ i : Fin n, ∑ j : Fin n, weight M (gap i j) ≤ n * 2 := by
    have bound : 8 / M^2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < M))]
      nlinarith
    have h := Finset.sum_le_sum (s := univ) fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      (row_cube_bound hM i).trans bound
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pointwise_error hM hn i j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (n:ℝ)*(π^2/n)=π^2 by field_simp]
  linarith only [h₁,total_lower n hM]

end RankCompetition.NR01.Transfer
