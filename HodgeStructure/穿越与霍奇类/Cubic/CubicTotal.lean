import CubicSix

namespace CubicBlocks

variable {l m : ℤ}

theorem scaled {a b : ℤ} (hl : 0 ≤ l) (hm : 0 ≤ m) (eq : l*(l+1)=3*m^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*(a+1) ≤ 3*b^2) :
    0 ≤ 3*(2*l+1)*b - 6*m*a ∧
      (0 < a → 2*m ≤ 3*(2*l+1)*b - 6*m*a) := by
  by_cases za : a = 0
  · subst a
    exact ⟨by nlinarith [mul_nonneg hl hb],by omega⟩
  have sq : (3*(2*l+1)*b)^2 ≥ (2*m*(3*a+1))^2 := by
    have z : 0 ≤ 27*b^2 - (3*a+1)^2 := by
      have : 1 ≤ a := by omega
      linarith
    have e : (3*(2*l+1)*b)^2 - (2*m*(3*a+1))^2 =
        9*b^2+4*m^2*(27*b^2-(3*a+1)^2) := by
      linear_combination 36*b^2 * eq
    nlinarith [mul_nonneg (sq_nonneg m) z]
  have pos : 0 ≤ 3*(2*l+1)*b := by nlinarith [mul_nonneg hl hb]
  have val : 2*m*(3*a+1) ≤ 3*(2*l+1)*b := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < 2*m*(3*a+1)+3*(2*l+1)*b by omega)]
  exact ⟨by linarith,fun _ => by linarith⟩

/-- Joint integer estimate. The extra slack at one occupied place suffices
    for *six* places, even if the costs are redistributed arbitrarily. -/
theorem aggregate {a b : Place → ℤ} (hl : 0 ≤ l) (hm : 0 ≤ m) (eq : l*(l+1)=3*m^2)
    (hp : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ a i*(a i+1) ≤ 3*(b i)^2)
    (budget : (∑ i, a i) + (∑ i, b i) ≤ 6*(l+m)) :
    ∑ i, a i ≤ 6*l := by
  by_contra! bad
  have big : 6*l+1 ≤ ∑ i, a i := by omega
  have small : ∑ i, b i ≤ 6*m-1 := by omega
  have nonzero : ∃ i, 0 < a i := by
    by_contra! h
    have hz : ∑ i, a i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    omega
  obtain ⟨j,hj⟩ := nonzero
  have sc := fun i => scaled hl hm eq (hp i).1 (hp i).2.1 (hp i).2.2
  have lower : 2*m ≤ ∑ i, (3*(2*l+1)*b i-6*m*a i) :=
    ((sc j).2 hj).trans
      (Finset.single_le_sum (f := fun i => (3*(2*l+1)*b i-6*m*a i))
        (fun i _ => (sc i).1) (Finset.mem_univ _))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at lower
  have bound : 10*m < 3*(2*l+1) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 10*m+3*(2*l+1) by omega)]
  have u := mul_le_mul_of_nonneg_left small (show 0 ≤ 3*(2*l+1) by omega)
  have v := mul_le_mul_of_nonneg_left big (show 0 ≤ 6*m by omega)
  linarith

end CubicBlocks
