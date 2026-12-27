module

public import FixedXC.Bands

/-! Endpoint coefficients and changes of the largest coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {r n : ℕ} {Q : ℝ} {A : Fin n → Fin r → ℝ}

namespace Rapid

theorem between (h : Rapid Q A) (hQ : 0 < Q) {a i b : Fin n} (hai : a < i) (hib : i < b) :
    Between Q (A a) (A b) (A i) := by
  intro q j hj
  rcases lt_or_gt_of_ne hj with hj|hj
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (min_le_left (A a q / A a j) _) (h.1 i j).le) hQ.le).trans ?_
    have hp := h.1 a j
    field_simp
    linarith only [h.2 a i hai j q hj]
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (min_le_right _ (A b q / A b j)) (h.1 i j).le) hQ.le).trans ?_
    have hp := h.1 b j
    field_simp
    linarith only [h.2 i b hib q j hj]

theorem majors (h : Rapid Q A) (hQ : 1 < Q) (hr : 0 < r) (c : Row r) :
    ∃ p : Fin n → Fin r, Monotone p ∧ ∀ i, Major (A i) c (p i) := by
  by_cases hz : ∀ j, c j = 0
  · refine ⟨fun _ => ⟨0,hr⟩, monotone_const, fun i j => ?_⟩
    simp [hz]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  have non : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j,Finset.mem_univ _⟩
  choose p _ hp using fun i => Finset.univ.exists_max_image (fun a => A i a * |c a|) non
  have dom (i) : Major (A i) c (p i) := fun a => hp i a (Finset.mem_univ _)
  have pos (i) : 0 < A i (p i) * |c (p i)| :=
    (mul_pos (h.1 i j) (abs_pos.mpr hj)).trans_le (dom i j)
  refine ⟨p, ?_,dom⟩
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|lt
  · exact le_rfl
  by_contra! bad
  have err := h.2 x y lt (p y) (p x) bad
  have cmp := mul_le_mul (dom x (p y)) (dom y (p x))
    (mul_nonneg (h.1 _ _).le (abs_nonneg _)) (pos x).le
  have upper : Q * ((A x (p x) * |c (p x)|) * (A y (p y) * |c (p y)|)) ≤
      (A x (p x) * |c (p x)|) * (A y (p y) * |c (p y)|) := by
    refine le_trans ?_ cmp
    linarith only [mul_le_mul_of_nonneg_right err
      (mul_nonneg (abs_nonneg (c (p x))) (abs_nonneg (c (p y))))]
  exact (not_lt.mpr upper) (lt_mul_of_one_lt_left (mul_pos (pos x) (pos y)) hQ)

end Rapid

variable {u v w c : Row r} {p q : Fin r}

lemma Between.symm (h : Between Q u v w) : Between Q v u w := by
  intro i j e
  rw [min_comm]
  exact h i j e

lemma env_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (p q j : Fin r) :
    0 < env u v p q j :=
  mul_pos (div_pos (hu _) (hu _)) (lt_min (div_pos (hu _) (hu _)) (div_pos (hv _) (hv _)))

lemma env_bound (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hp : Major u c p) (hq : Major v c q) (j : Fin r) :
    |c j| ≤ env u v p q j * |c p| := by
  have a (l) : |c l| ≤ u p / u l * |c p| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hu l), mul_comm]
    exact hp l
  unfold env
  rw [mul_min_of_nonneg _ _ (div_pos (hu p) (hu q)).le,
      min_mul_of_nonneg _ _ (abs_nonneg _), le_min_iff]
  constructor
  · rw [div_mul_div_cancel₀ (hu q).ne']
    exact a j
  · have aux : |c j| ≤ v q / v j * |c q| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hv j), mul_comm]
      exact hq j
    exact aux.trans ((mul_le_mul_of_nonneg_left (a q) (div_pos (hv q) (hv j)).le).trans_eq
      (by ring))

lemma Between.bound (h : Between Q u v w) (hQ : 1 ≤ Q) (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (p q j : Fin r) :
    env u v p q j * w j ≤ u p / u q * w q := by
  by_cases hj : j = q
  · subst j
    simp [env, (hu q).ne', (hv q).ne']
  unfold env
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos (hu _) (hu _)).le
  exact (le_mul_of_one_le_left (mul_nonneg (le_min (div_pos (hu _) (hu _)).le
    (div_pos (hv _) (hv _)).le) (hw _).le) hQ).trans (h q j hj)

end FixedXC
