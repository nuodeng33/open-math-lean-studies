import MAISO4Gain
/-! # From the polynomial test to arbitrary null triples
Restore arbitrary signed rows, then pass to the boundary of vanishing
off-target slopes by continuity on the compact input cube. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

open MeasureTheory SparseUniform O4FirstCap Rank Filter Set
open scoped Topology

theorem row_ineq (h : Central) (g : X 3) (d : ℝ) (i : Fin 3) (ha : 0 < g i)
    (hb : g (i.succAbove 0) ≠ 0) (hc : g (i.succAbove 1) ≠ 0) :
    1/3 - gain (g i) |g (i.succAbove 0)| |g (i.succAbove 1)| ≤
    ∫ v, err g d i v ∂inputLaw 3 0 := by
  rw [err_exact le_rfl zero_le_one]
  obtain ⟨he,hf⟩ := raw g d i ha hb hc
  have hw : mixed 0 g d i ^ 2 ≤
      gain (g i) |g (i.succAbove 0)| |g (i.succAbove 1)| * moment 0 2 g d := by
    rw [he,hf]
    exact compare_all h ha (abs_pos.mpr hb) (abs_pos.mpr hc) _
  have h0 : 0 ≤ moment 0 2 g d := integral_nonneg fun _ => sq_nonneg _
  rcases h0.eq_or_lt with hm|hm
  · have hz : mixed 0 g d i = 0 := by nlinarith only [show (mixed 0 g d i)^2 ≤ 0 by simpa [←hm] using hw]
    have hn : 0 ≤ gain (g i) |g (i.succAbove 0)| |g (i.succAbove 1)| := by
      unfold gain
      dsimp only
      have hb' := abs_pos.mpr hb
      have hc' := abs_pos.mpr hc
      refine add_nonneg (by positivity) (div_nonneg ?_ (by norm_num))
      apply basic_nonneg (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
        (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
    linarith
  apply le_of_mul_le_mul_right _ hm
  nlinarith only [hw,sq_nonneg (moment 0 2 g d - mixed 0 g d i)]

theorem switched (a b c : ℝ) (hb : b ≠ 0) :
    gain a |b| |c| = gain a b c ∧ gain a |c| |b| = gain a b c := by
  simp only [gain,basic,sq_abs]
  constructor
  · trivial
  · rw [add_comm (c^2)]
    have h := sq_pos_of_ne_zero hb
    field_simp
    ring

theorem nonsingular (h : Central) (g : X 3) (d : ℝ) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : 0 < g i) (hb : g j ≠ 0) (hc : g k ≠ 0) :
    1/3 - gain (g i) (g j) (g k) ≤ ∫ v, err g d i v ∂inputLaw 3 0 := by
  have hcase : i.succAbove 0 = j ∧ i.succAbove 1 = k ∨
      i.succAbove 0 = k ∧ i.succAbove 1 = j := by
    revert hij hik hjk
    clear ha hb hc
    revert i j k
    decide
  obtain ⟨h₁,h₂⟩ := switched (g i) (g j) (g k) hb
  rcases hcase with ⟨he,hf⟩|⟨he,hf⟩
  · simpa only [he,hf,h₁] using row_ineq h g d i ha (he.symm ▸ hb) (hf.symm ▸ hc)
  · simpa only [he,hf,h₂] using row_ineq h g d i ha (he.symm ▸ hc) (hf.symm ▸ hb)

theorem all_rows (h : Central) : ScalarBound := by
  intro i j k hij hik hjk g d ha hl
  let u : ℝ → X 3 := fun t r => if g r = 0 then t else g r
  have hu : Continuous u := by
    apply continuous_pi
    intro r
    by_cases hr : g r = 0 <;> simp [u,hr,continuous_const,continuous_id']
  have h0 : u 0 = g := by ext r; by_cases hr : g r = 0 <;> simp [u,hr]
  have hn {t : ℝ} (ht : 0 < t) (l : Fin 3) : u t l ≠ 0 := by
    by_cases hr : g l = 0 <;> simp [u,hr,ht.ne']
  have he (t : ℝ) : u t i = g i := by simp [u,ha.ne']
  have h₁ : ContinuousAt (fun t => 1/3 - gain (u t i) (u t j) (u t k)) 0 := by
    have hl' : (u 0 j)^2 + (u 0 k)^2 ≠ 0 := by rw [h0]; exact hl.ne'
    have hp : (u 0 i)^2 + ((u 0 j)^2 + (u 0 k)^2) ≠ 0 := by rw [h0]; positivity
    unfold gain basic
    dsimp
    fun_prop (disch := first | assumption | exact mul_ne_zero (by norm_num) hp | norm_num)
  let f : ℝ → X 3 → ℝ := fun t v => err (u t) d i v
  have hf : Continuous f.uncurry := by
    simp only [f,err,relu,affineRow]
    fun_prop
  letI := inputLaw_probability 3 (le_refl (0:ℝ)) zero_le_one
  have h₂ := continuous_parametric_integral_of_continuous (μ := inputLaw 3 0)
    hf (show IsCompact (Icc (0 : X 3) 1) from isCompact_Icc)
  rw [Measure.restrict_eq_self_of_ae_mem (inputLaw_ae_unit 3 le_rfl zero_le_one)] at h₂
  have hp := le_of_tendsto_of_tendsto h₁.continuousWithinAt
    (h₂.continuousWithinAt (x:=0) (s:=Ioi 0)) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact nonsingular h (u t) d i j k hij hik hjk (by rwa [he]) (hn ht j) (hn ht k))
  dsimp only [f] at hp
  rw [h0] at hp
  refine le_trans (le_of_eq ?_) hp
  dsimp [gain]
  field_simp
  ring

theorem dense_of_central (h : Central) : DenseThree := dense_of_scalar (all_rows h)

#print axioms dense_of_central

end
end MAIS.O4.Dense
