import MAISO4Fresh

/-! # Explicit one-coordinate row lower bound at high slopes
The estimate holds at every intercept, hence survives arbitrary interference. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}


open scoped Interval

/-- Clip the intercept to [−a,0] for a≥1. No convexity assumption on the full model. -/
theorem threshold_dominates {a : ℝ} (ha : 1 ≤ a) (d : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
    (x - relu (a * (x - r))) ^ 2 ≤ (x - relu (a * x + d)) ^ 2 := by
  have hp : 0 < a := by linarith
  by_cases ht : 0 ≤ d
  · refine ⟨0,le_rfl,zero_le_one,fun x hx => ?_⟩
    have hax : x ≤ a*x := le_mul_of_one_le_left hx.1 ha
    rw [sub_zero,relu,relu,max_eq_right (hx.1.trans hax),max_eq_right (by linarith [hx.1])]
    nlinarith [mul_nonneg (show 0 ≤ a*x-x by linarith) ht]
  by_cases hl : d ≤ -a
  · refine ⟨1,zero_le_one,le_rfl,fun x hx => ?_⟩
    have hax : a*x ≤ a := mul_le_of_le_one_right hp.le hx.2
    rw [relu,relu,max_eq_left (by linarith),max_eq_left (by linarith)]
  · refine ⟨-d/a,div_nonneg (by linarith) hp.le,(div_le_one hp).2 (by linarith),fun x _ => ?_⟩
    rw [show a*(x- -d/a) = a*x+d by field_simp; ring]

theorem uniform_floor {a : ℝ} (ha : 1 ≤ a) (d : ℝ) :
    (a-1)^2/(3*(a+1)^2) ≤ ∫ x in 0..1, (x - relu (a*x+d))^2 := by
  obtain ⟨r,hr,hr',he⟩ := threshold_dominates ha d
  refine le_trans ?_ (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold relu; fun_prop) he)
  apply sub_nonneg.mp
  rw [ownUniformLoss_threshold_gap ha hr hr']
  have hm : 0 ≤ a+2-(a+1)*r := by
    linarith [mul_le_of_le_one_right (show 0 ≤ a+1 by linarith) hr']
  positivity

def K (S : ℝ) : ℝ := 16 / (3 * (1 - S))

theorem K_large (hS : 0 ≤ S) (hu : S < 1) : 1 ≤ K S := by
  unfold K
  rw [le_div_iff₀ (by linarith : 0 < 3 * (1-S))]
  linarith

theorem cost_high {a : ℝ} (hS : 0 ≤ S) (hu : S < 1) (ha : K S ≤ a) :
    variance S < (1-S) * ((a-1)^2/(3*(a+1)^2)) := by
  have h1 := (K_large hS hu).trans ha
  have hd : 0 < 3 * (1-S) := by linarith
  have he := (div_le_iff₀ hd).mp ha
  have hp : 0 < 1-S := by linarith
  calc
    variance S = (1-S)*((4-3*(1-S))/12) := by unfold variance; ring
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ hp
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ a),
        show 0 < (1-S)*a by positivity]

theorem mix_floor {a : ℝ} (hS : 0 ≤ S) (hu : S < 1) (ha : 1 ≤ a) (d : ℝ) :
    (1-S) * ((a-1)^2/(3*(a+1)^2)) ≤
      ∫ x, (x - relu (a*x+d))^2 ∂coordinateLaw S := by
  rw [integral_coordinateLaw hS hu.le (by unfold relu; fun_prop)]
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (uniform_floor ha d) (by linarith))

theorem row_high {W : Net n m} {i : Fin m} (hS : 0 ≤ S) (hu : S < 1)
    (ha : K S ≤ (W.transpose * W) i i) (b : X m) :
    variance S < row S W b i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    letI := coordinateLaw_probability hS hu.le
    letI := inputLaw_probability m hS hu.le
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
    have hp : MeasurePreserving eqv ((coordinateLaw S).prod (inputLaw m S))
        (inputLaw (m+1) S) :=
      (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw S) i).symm _
    let g := (W.transpose * W) i
    let f := err g (b i) i
    have hi : Integrable (fun z => f (eqv z)) ((coordinateLaw S).prod (inputLaw m S)) :=
      (hp.integrable_comp_emb eqv.measurableEmbedding).2
        (input_integrable hS hu.le (err_cont _ _ _))
    let D := (1-S) * ((g i-1)^2/(3*(g i+1)^2))
    refine lt_of_lt_of_le (cost_high hS hu ha) ?_
    change D ≤ ∫ x, f x ∂inputLaw (m+1) S
    rw [integral_split_coord hS hu.le i (err_cont _ _ _)]
    have he : D = ∫ _ : X m, D ∂inputLaw m S := by simp
    refine he.trans_le (integral_mono (integrable_const D) hi.integral_prod_right ?_)
    intro y
    let x : X (m+1) := Fin.insertNth i 0 y
    let d := b i + ∑ k ∈ Finset.univ.erase i, g k * x k
    have heq (t : ℝ) : f (Fin.insertNth i t y) = (t - relu (g i * t + d)) ^ 2 := by
      have hh : (Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) i t y) = Function.update x i t := by
        simp [x]
      change err g (b i) i _ = _
      rw [hh,err,freeze_affine,Function.update_self]
      unfold d
      rw [show b i + g i * t + ∑ k ∈ Finset.univ.erase i, g k * x k =
        g i*t + (b i + ∑ k ∈ Finset.univ.erase i, g k * x k) by ring]
    change D ≤ ∫ t, f (Fin.insertNth i t y) ∂coordinateLaw S
    simp_rw [heq]
    exact mix_floor hS hu ((K_large hS hu).trans ha) d

#print axioms row_high

end
end MAIS.O4.Rank
