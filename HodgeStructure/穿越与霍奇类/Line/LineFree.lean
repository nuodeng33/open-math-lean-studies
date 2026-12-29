import LineLast

noncomputable section
namespace LineCost

theorem unfoldFree {n : ℕ} (hn : 0 < n)
    {d r : ℝ} {p q x y e : Fin n → ℝ}
    (he : ∀ i, |e i| = 1) (hp : ∀ i, |x i| ≤ 6*p i)
    (hq : ∀ i, |y i| ≤ 6*q i) (hd : ∀ i, p i + q i = d)
    (hr : (n : ℝ) * (5*r) = ∑ i, e i * (x i - y i)) :
    5 * |r| ≤ 6*d := by
  have h : |(n : ℝ) * (5*r)| ≤ (n : ℝ) * (6*d) := by
    rw [hr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, 6*d := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,he,one_mul]
        exact (abs_sub _ _).trans (by linarith [hp i,hq i,hd i])
      _ = _ := by simp
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos hpos,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h
  exact (mul_le_mul_iff_right₀ hpos).mp h

theorem pairFree {d r s : ℝ} (hs : |s| = 1) {p q x y u v e : Fin 5 → ℝ}
    (he : ∀ i, |e i| = 1) (hp : ∀ i, One (p i) s (x i) (y i))
    (hq : ∀ i, One (q i) s (u i) (v i)) (hd : ∀ i, p i + q i = d)
    (hr : 25*r = ∑ i, e i * ((5*x i-s*y i) - (5*u i-s*v i))) :
    5 * |r| ≤ 6*d := by
  apply unfoldFree (by decide : 0 < 5) (x := fun i => 5*x i-s*y i)
    (y := fun i => 5*u i-s*v i) he (fun i => corrected hs (hp i))
    (fun i => corrected hs (hq i)) hd
  rw [← hr]
  norm_num
  ring

theorem pairFull {d r s t : ℝ} (hs : |s| = 1) (ht : |t| ≤ d)
    (hr : 20 * |r| = |5*5 - s*s| * |t|) :
    5 * |r| ≤ 6*d := by
  rw [pairDet hs] at hr
  norm_num at hr
  linarith

theorem freeLift {k : ℕ} {d r : ℝ} {p q x y e : Fin (k+4) → ℝ}
    (he : ∀ i, |e i| = 1) (hp : ∀ i, 5*|x i| ≤ 6*p i)
    (hq : ∀ i, 5*|y i| ≤ 6*q i) (hd : ∀ i, p i + q i = d)
    (hr : ((k+4:ℕ):ℝ) * r = ∑ i, e i * (x i - y i)) :
    5 * |r| ≤ 6*d := by
  apply unfoldFree (by omega : 0 < k+4) (x := fun i => 5*x i) (y := fun i => 5*y i) he _ _ hd
  · rw [mul_left_comm,hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro i
    simpa [abs_mul] using hp i
  · intro i
    simpa [abs_mul] using hq i

end LineCost
