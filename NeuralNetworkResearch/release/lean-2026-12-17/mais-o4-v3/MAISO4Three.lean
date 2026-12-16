import MAISO4Mixed
import MAISO4Analytic
/-! # A single genuine three-feature row, disintegrated in either order -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def U (a z : ℝ) := ∫ x, (x - relu (a*x+z))^2 ∂coordinateLaw 0
def R (q a z : ℝ) := (1-q)*(relu z)^2+q*U a z
def T (q a g b : ℝ) := ∫ y, R q a (g*y+b) ∂coordinateLaw (1-q)
def L (q a g h b : ℝ) := ∫ z, T q a g (h*z+b) ∂coordinateLaw (1-q)
def H (g b : ℝ) := ∫ y, relu (g*y+b)^2 ∂coordinateLaw 0
def V (a g b : ℝ) := ∫ y, U a (g*y+b) ∂coordinateLaw 0

variable {α : Type} [TopologicalSpace α] [FirstCountableTopology α] [LocallyCompactSpace α] {q a z g h b : ℝ}

theorem contE {f : α → ℝ → ℝ} (s : ℝ) (h : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ t, f p t ∂coordinateLaw s) := by
  letI := coordinateLaw_finite s
  have he := continuous_parametric_integral_of_continuous (μ := coordinateLaw s)
    h (show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc)
  rw [Measure.restrict_eq_self_of_ae_mem (coordinateLaw_ae_unit s)] at he
  exact he

@[fun_prop] theorem contU {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => U (u p) (v p)) := by
  unfold U
  apply contE
  unfold Function.uncurry relu
  fun_prop

@[fun_prop] theorem contR {u v w : α → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun p => R (u p) (v p) (w p)) := by
  unfold R relu
  fun_prop

@[fun_prop] theorem contT {u v w : α → ℝ} (q : ℝ) (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun p => T q (u p) (v p) (w p)) := by
  unfold T
  apply contE
  unfold Function.uncurry
  fun_prop

@[fun_prop] theorem contH {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => H (u p) (v p)) := by
  unfold H
  apply contE
  unfold Function.uncurry relu
  fun_prop

@[fun_prop] theorem contV {u v w : α → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun p => V (u p) (v p) (w p)) := by
  unfold V
  apply contE
  unfold Function.uncurry
  fun_prop

theorem R_eq (hq : 0 ≤ q) (hu : q ≤ 1) (a z : ℝ) :
    (∫ x, (x-relu (a*x+z))^2 ∂coordinateLaw (1-q)) = R q a z := by
  rw [split_law (by linarith) (by linarith) (by unfold relu; fun_prop)]
  unfold R U
  simp only [mul_zero,zero_add]
  ring

theorem T_eq (hq : 0 ≤ q) (hu : q ≤ 1) (a g b : ℝ) :
    T q a g b = (1-q)*R q a b + q*((1-q)*H g b + q*V a g b) := by
  unfold T
  rw [split_law (by linarith) (by linarith) (by fun_prop),mul_zero,zero_add,
    show 1-(1-q) = q by ring]
  unfold R H V
  rw [integral_add (coordinate_integrable _ (by unfold relu; fun_prop))
    (coordinate_integrable _ (by fun_prop)),integral_const_mul,integral_const_mul]

theorem L_swap (q a g h b : ℝ) : L q a g h b = L q a h g b := by
  letI := coordinateLaw_finite (1-q)
  unfold L T
  rw [integral_integral_swap (pair_integrable (1-q) (by unfold Function.uncurry; fun_prop))]
  simp_rw [show ∀ y z : ℝ, g*y+(h*z+b) = h*z+(g*y+b) from fun _ _ => by ring]

abbrev W3 := Net 2 3
abbrev X3 := X 3

def G (W : W3) := W.transpose * W

theorem row_L (hq : 0 ≤ q) (hu : q ≤ 1) (W : W3) (b : X3)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    row (1-q) W b i = L q (G W i i) (G W i j) (G W i k) (b i) := by
  have hs : 0 ≤ 1-q := by linarith
  have ht : 1-q ≤ 1 := by linarith
  change (∫ x, err (G W i) (b i) i x ∂inputLaw 3 (1-q)) = _
  rw [integral_split_coord hs ht i (err_cont _ _ _)]
  simp only [err,Fin.insertNth_apply_same,insert_affine,R_eq hq hu]
  rw [integral_split_coord hs ht (0 : Fin 2) (by unfold affineRow; fun_prop)]
  simp only [insert_affine]
  simp only [affineRow,Fin.sum_univ_one,Function.comp_apply]
  simp_rw [show ∀ (x : X 1), b i + G W i (i.succAbove ((0 : Fin 2).succAbove 0))*x 0 =
      G W i (i.succAbove 1)*x 0 + b i from fun x => add_comm _ _]
  change (∫ x, T q (G W i i) (G W i (i.succAbove 0)) (G W i (i.succAbove 1)*x 0 + b i)
    ∂inputLaw 1 (1-q)) = _
  rw [marginal_integral hs ht 0 (f:=fun z => T q (G W i i) (G W i (i.succAbove 0))
    (G W i (i.succAbove 1)*z + b i)) (by fun_prop)]
  change L q (G W i i) (G W i (i.succAbove 0)) (G W i (i.succAbove 1)) (b i) = _
  have he : (i.succAbove 0=j ∧ i.succAbove 1=k) ∨ (i.succAbove 0=k ∧ i.succAbove 1=j) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
  rcases he with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
  · rw [h,h',L_swap]

theorem U_nonneg (a b : ℝ) : 0 ≤ U a b := integral_nonneg fun _ => sq_nonneg _
theorem H_nonneg (g b : ℝ) : 0 ≤ H g b := integral_nonneg fun _ => sq_nonneg _
theorem V_nonneg (a g b : ℝ) : 0 ≤ V a g b := integral_nonneg fun _ => U_nonneg _ _

theorem row_events (hq : 0 ≤ q) (hu : q ≤ 1) (a g h b : ℝ) :
    q*(1-q)^2*(U a b+H g b+H h b) + q^2*(1-q)*(V a g b+V a h b) ≤
      L q a g h b := by
  unfold L
  rw [split_law (by linarith) (by linarith) (by fun_prop),mul_zero,zero_add,
    show 1-(1-q) = q by ring,T_eq hq hu]
  have hp : 0 ≤ 1-q := sub_nonneg.mpr hu
  have ht : (1-q)*((1-q)*H h b + q*V a h b) ≤
      ∫ x, T q a g (h*x+b) ∂coordinateLaw 0 := by
    unfold H V
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (coordinate_integrable _ (by unfold relu; fun_prop))
        (coordinate_integrable _ (by fun_prop)),← integral_const_mul]
    refine integral_mono (coordinate_integrable _ (by unfold relu; fun_prop))
      (coordinate_integrable _ (by fun_prop)) fun x => ?_
    rw [T_eq hq hu]
    exact le_add_of_nonneg_right (mul_nonneg hq (add_nonneg
      (mul_nonneg hp (H_nonneg ..)) (mul_nonneg hq (V_nonneg ..))))
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht hq))
  unfold R
  linarith only [show 0 ≤ (1-q)^3*(relu b)^2 by positivity]

#print axioms row_L
#print axioms row_events

end
end MAIS.O4.Endpoint
