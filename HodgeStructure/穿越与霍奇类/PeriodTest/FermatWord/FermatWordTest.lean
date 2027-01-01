import FermatWordFreq

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- A violation on a rational translate of a torus forces an integer frequency
    of uniformly bounded denominator on every balanced torsion point in it. -/
theorem small_freq (V : I → J → ℤ) (c : I → ℚ) (b : ℝ)
    (y : J → ℝ) (hy : ¬ConstantAge b (chart V c y)) :
    ∃ (T : Type) (_ : Fintype T) (h : T → I → ℤ) (N : ℕ),
      ∀ {d : ℕ} [NeZero d] (a : I → ZMod d), Balanced a b →
        ∀ z, point a = chart V c z → ∃ j, row V (h j) ≠ 0 ∧ (freq a (h j)).den ≤ N := by
  obtain ⟨P,S,ε,q,hP,hε,hq,gap⟩ := obstacle V c b y hy
  obtain ⟨T,ft,w,h,hz,hw⟩ := shifted hP V S
  let A := ∑ j, ‖w j‖
  have ha : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let δ := ε / (A+1)
  have hd : 0 < δ := div_pos hε (by linarith)
  have he : A * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / δ^2)
  refine ⟨T,ft,h,N,?_⟩
  intro d _ a hb z heq
  let D := d*q
  let _ : NeZero D := ⟨Nat.mul_ne_zero (NeZero.ne d) hq.ne'⟩
  have hdD : d ∣ D := dvd_mul_right _ _
  have hp := gap a hb z heq hdD (dvd_mul_left q d)
  by_contra! bad

  have single (j : T) :
      ‖w j * ∑ u : (ZMod D)ˣ, phase ((u.val.val : ℝ)*freq a (h j))‖ ≤
        ‖w j‖ * (δ * D.totient) := by
    by_cases hj : row V (h j) = 0
    · simp [hz j hj]
    have hbig : 2 < ((freq a (h j)).den : ℝ) * δ^2 :=
      (div_lt_iff₀ (pow_pos hd 2)).mp (hN.trans (Nat.cast_lt.mpr (bad j hj)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (phase_small _ (dvd_trans (freq_den _ _) hdD) _ hd hbig).le (norm_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => single j)
  have hh := (norm_sum_le _ _).trans hsum
  rw [← average V S w h hw a D,Complex.norm_real,Real.norm_eq_abs,
      ← Finset.sum_mul] at hh
  have bound := hp.trans ((le_abs_self _).trans hh)
  have pos : 0 < (D.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos D))
  rw [← mul_assoc] at bound
  exact (mul_lt_mul_of_pos_right he pos).not_ge bound

end
end FermatWord
