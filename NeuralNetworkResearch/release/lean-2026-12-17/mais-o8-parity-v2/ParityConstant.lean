import ParityPhi

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Real Mixed

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ}

theorem flat_of_bad (h : Smooth M₀ K W k η) (hy : motion η Y)
    (ha : ∀ n, a (Y n) ≠ 0) (hl : l < r) (hb : LowRun M₀ Y l r)
    (hs : meter Y r-meter Y l ≤ T+1) (ht : η ≤ 1) (hσ : σ ≤ 1/2)
    (hu : 8*η*cost K W*(T+1) ≤ σ) (hbad : reserve h Y l < reserve h Y r) :
    ∃ M s, 0 < M ∧ M ≤ M₀ ∧ Flat σ M s Y l r := by
  have he := h.step
  obtain ⟨j,hj,hm⟩ := exists_max_image (Ico l r) (fun i => |a (Y i)|)
    (nonempty_Ico.mpr hl)
  obtain ⟨hs',h0⟩ := pick_sign (Y j)
  let M := |a (Y j)|
  have hp : 0 < M := abs_pos.mpr (ha j)
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  have hx : M ≤ M₀ := (hb j hj hj'.le).le
  have hY : Ceiling M Y l r := fun i hi hi' => hm i (mem_Ico.mpr ⟨hi,hi'⟩)
  refine ⟨M,hs',hp,hx,flat_of_peak h0 rfl hp hY hσ ?_⟩
  have hfee : running fuel Y r-running fuel Y l ≤ cost K W*M^2*(T+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (cost_pos h.km W).le (sq_nonneg M)))
    have hh := (sub_pos.mpr hbad).trans_le (fuel_le h hy hl.le hY hx)
    exact (sub_pos.mp (pos_of_mul_pos_right hh (sq_nonneg η))).le
  intro i hi hi'
  apply le_of_mul_le_mul_left _ hp
  apply le_trans (phiA_lower (a (Y j)) (a (Y i)))
  linarith only [fuel_phi he ht hy hi hi'.le hj hj'.le,
    mul_le_mul_of_nonneg_left hfee he.le, mul_le_mul_of_nonneg_right hu (sq_nonneg M)]

theorem Flat.travel (h : Flat σ M s Y l r) (he : 0 < η) (hl : l ≤ r) :
    η*M/2*(meter Y r-meter Y l) ≤ time η Y r-time η Y l ∧
    time η Y r-time η Y l ≤ η*M*(meter Y r-meter Y l) := by
  constructor
  · rw [mul_sub]
    apply chain_le (f:=fun i => η*M/2*meter Y i) hl
    intro i hi hi'
    rw [dt,←mul_sub,meter_inc,τ]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left (h.band i hi hi').2.1 he.le]) (R_nn _)
  · rw [mul_sub]
    apply chain_le (g:=fun i => η*M*meter Y i) hl
    intro i hi hi'
    rw [dt,←mul_sub,meter_inc,τ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.band i hi hi').2.2 he.le) (R_nn _)

theorem Flat.travel2 (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hi : l ≤ i) (hi' : i ≤ r) (hj : l ≤ j) (hj' : j ≤ r) (e : Site) :
    |g (u (Y i)) e-g (u (Y j)) e| ≤ 2000000*(η*M*(meter Y r-meter Y l)) := by
  have aux (a b : ℕ) (h1 : l ≤ a) (h2 : a ≤ b) (h3 : b ≤ r) :
      |g (u (Y b)) e-g (u (Y a)) e| ≤ 2000000*(η*M*(meter Y r-meter Y l)) := by
    apply le_trans (trip he hy e h2)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (sub_le_sub (time_mono he Y h3) (time_mono he Y h1)).trans
      (h.travel he ((h1.trans h2).trans h3)).2
  rcases le_total j i with v|v
  · exact aux j i hj v hi'
  · rw [abs_sub_comm]; exact aux i j hi v hj'

end MAIS.CoinLine.Parity
