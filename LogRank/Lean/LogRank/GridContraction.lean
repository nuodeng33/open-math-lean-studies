module

public import LogRank.GridNeighbors

/-! The common neighborhood shrinks by a constant fraction after
a block of rows. All scale estimates are for positive integer parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_two (hn : 0 < n) : 2 ≤ scale n := by
  simpa [scale] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ 4*n by omega))

theorem keep_nonneg (hd : 0 < D) : 0 ≤ keep D := by
  have hm : (1:ℝ) ≤ D := by exact_mod_cast hd
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))

theorem keep_half (hd : 0 < D) : keep D^(2*D) ≤ (2:ℝ)⁻¹ := by
  let a := (2*(D:ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hx : 2 ≤ (1+a)^(2*D) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ a) (2*D))
    push_cast
    unfold a
    rw [mul_inv_cancel₀ (by positivity)]
    norm_num
  rw [← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left hx (pow_nonneg (keep_nonneg hd) _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (keep_nonneg hd) (by positivity))
    (by change (1-a)*(1+a) ≤ 1; nlinarith)

theorem keep_pow (hd : 0 < D) (n : ℕ) :
    keep D ^ side D n ≤ (scale n)⁻¹ ^ 2 := by
  rw [show side D n = 2*D*(4*n)*2 by unfold side; ring,pow_mul,pow_mul,scale,
    ← inv_pow]
  exact pow_le_pow_left₀ (by have := keep_nonneg hd; positivity)
    (pow_le_pow_left₀ (pow_nonneg (keep_nonneg hd) _) (keep_half hd) _) _

open scoped Classical in
def slow (f : X → Y → Bool) (b : Bool) (D : ℕ) (B : Finset Y) :=
  univ.filter fun x => keep D * frac B ≤ frac (neighbors f b x B)

omit [Nonempty X] [Nonempty Y] in
theorem DenseErrors.slow (h : DenseErrors f b D n) (B : Finset Y)
    (hb : (scale n)⁻¹ ^ 2 < frac B) :
    frac (Grid.slow f b D B) ≤ (scale n)⁻¹ ^ 2 := by
  classical
  let A := Grid.slow f b D B
  by_cases ha : A.Nonempty
  · have hn : B.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he] at hb
      simp [frac] at hb
      exact (sq_nonneg _).not_gt hb
    have hd : Nonempty Y := ⟨hn.choose⟩
    have he := h A B ha hn (many_hits A B ha hn fun _ hx => (mem_filter.mp hx).2)
    apply le_of_mul_le_mul_right _ ((sq_nonneg _).trans_lt hb)
    exact he.trans ((show (scale n)⁻¹ ^ 4 = (scale n)⁻¹ ^ 2 * (scale n)⁻¹ ^ 2
      by ring).le.trans (mul_le_mul_of_nonneg_left hb.le (sq_nonneg _)))
  change frac A ≤ _
  rw [not_nonempty_iff_eq_empty.mp ha]
  simpa [frac] using (sq_nonneg ((scale n)⁻¹))

end LogRank.Grid
