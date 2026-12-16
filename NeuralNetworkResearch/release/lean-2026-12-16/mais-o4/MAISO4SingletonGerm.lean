import MAISO4Single

/-! # Exact singleton germ through arbitrary changes of sign
Variables g and t are the two actual cross Gram entries. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def mean (q : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ x, ∫ y, f x y ∂coordinateLaw (1-q) ∂coordinateLaw (1-q)

def pos2 (q g t b : ℝ) := mean q fun x y => relu (g*y+(t*x+b))^2
def neg3 (q g t b : ℝ) := mean q fun x y => min (g*y+(t*x+b)) 0 ^ 3

variable {α : Type} [TopologicalSpace α] [FirstCountableTopology α] [LocallyCompactSpace α]
variable {q a g t b : ℝ}

@[fun_prop] theorem cont_pos2 (q : ℝ) {u v w : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p => pos2 q (u p) (v p) (w p)) := by
  unfold pos2 mean
  apply contE
  unfold Function.uncurry
  apply contE
  unfold Function.uncurry relu
  fun_prop

@[fun_prop] theorem cont_neg3 (q : ℝ) {u v w : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p => neg3 q (u p) (v p) (w p)) := by
  unfold neg3 mean
  apply contE
  unfold Function.uncurry
  apply contE
  unfold Function.uncurry
  fun_prop

theorem pos_scale {r : ℝ} (hr : 0 ≤ r) (q g t b : ℝ) :
    pos2 q (r*g) (r*t) (r*b) = r^2*pos2 q g t b := by
  have he (x y : ℝ) : relu (r*g*y+(r*t*x+r*b))^2 = r^2*relu (g*y+(t*x+b))^2 := by
    rw [show r*g*y+(r*t*x+r*b) = r*(g*y+(t*x+b)) by ring,relu,relu,← mul_pow,
      mul_max_of_nonneg _ _ hr,mul_zero]
  unfold pos2 mean
  simp_rw [he,integral_const_mul]

theorem neg_scale {r : ℝ} (hr : 0 ≤ r) (q g t b : ℝ) :
    neg3 q (r*g) (r*t) (r*b) = r^3*neg3 q g t b := by
  have he (x y : ℝ) : min (r*g*y+(r*t*x+r*b)) 0 ^ 3 = r^3*min (g*y+(t*x+b)) 0 ^ 3 := by
    rw [show r*g*y+(r*t*x+r*b) = r*(g*y+(t*x+b)) by ring,← mul_pow,
      mul_min_of_nonneg _ _ hr,mul_zero]
  unfold neg3 mean
  simp_rw [he,integral_const_mul]

theorem center_base (hq : 0 ≤ q) (hu : q ≤ 1) (a g b : ℝ) :
    (∫ y, base a (g*y+b) ∂coordinateLaw (1-q)) =
       base a (off q g b) + g^2*sigma q := by
  rw [← center_two hq hu _ ((a-1)*g+2*g*off q g b) _]
  apply integral_congr_ae
  filter_upwards with y
  unfold base off
  ring

theorem mean_base (hq : 0 ≤ q) (hu : q ≤ 1) (a g t b : ℝ) :
    (mean q fun x y => base a (g*y+(t*x+b))) =
       base a (off q (g+t) b) + (g^2+t^2)*sigma q := by
  letI := coordinateLaw_probability (s:=1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq)
  unfold mean
  simp_rw [center_base hq hu,show ∀ x, off q g (t*x+b) = t*x+off q g b from
    fun x => by unfold off;ring]
  rw [integral_add (coordinate_integrable _ (by unfold base; fun_prop)) (integrable_const _),
    integral_const, center_base hq hu]
  simp [off]
  ring

variable {f h : ℝ → ℝ → ℝ}

theorem mean_smul (q r : ℝ) (f : ℝ → ℝ → ℝ) :
    mean q (fun x y => r*f x y) = r*mean q f := by
  unfold mean
  simp_rw [integral_const_mul]

theorem fix_left (hf : Continuous f.uncurry) (x : ℝ) : Continuous (f x) :=
  hf.comp (continuous_const.prodMk continuous_id : Continuous (fun y => (x,y)))

theorem mean_add (q : ℝ) (hf : Continuous f.uncurry) (hh : Continuous h.uncurry) :
    mean q (fun x y => f x y+h x y) = mean q f + mean q h := by
  unfold mean
  rw [←integral_add (coordinate_integrable _ (contE _ hf))
    (coordinate_integrable _ (contE _ hh))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_add (coordinate_integrable _ (fix_left hf x))
    (coordinate_integrable _ (fix_left hh x))

theorem mean_mono (q : ℝ) (hf : Continuous f.uncurry) (hh : Continuous h.uncurry)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, f x y ≤ h x y) :
    mean q f ≤ mean q h := by
  refine integral_mono_ae (coordinate_integrable _ (contE _ hf))
    (coordinate_integrable _ (contE _ hh)) ?_
  filter_upwards [coordinateLaw_ae_unit _] with x hx
  refine integral_mono_ae (coordinate_integrable _ (fix_left hf x))
    (coordinate_integrable _ (fix_left hh x)) ?_
  filter_upwards [coordinateLaw_ae_unit _] with y hy using he x hx y hy

theorem mean_const (hq : 0 ≤ q) (hu : q ≤ 1) (r : ℝ) :
    mean q (fun _ _ => r) = r := by
  letI := coordinateLaw_probability (s:=1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq)
  simp [mean]

theorem mean_swap (q : ℝ) (hf : Continuous f.uncurry) :
    mean q f = mean q (fun x y => f y x) := by
  letI := coordinateLaw_finite (1-q)
  exact integral_integral_swap (pair_integrable _ hf)


theorem single_exact (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 < a)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ a+(g*y+(t*x+b))) :
    L q a g t b = (1-q)*pos2 q g t b +
      q*(base a (off q (g+t) b)+(g^2+t^2)*sigma q)+q*J a*neg3 q g t b := by
  rw [← mean_base hq hu]
  unfold pos2 neg3
  rw [← mean_smul, ← mean_smul, ← mean_smul,
     ← mean_add _ (by unfold Function.uncurry relu;fun_prop)
       (by unfold Function.uncurry base;fun_prop),
     ← mean_add _ (by unfold Function.uncurry base relu;fun_prop)
       (by unfold Function.uncurry;fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit (1-q)] with x hx
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit (1-q)] with y hy
  rw [R,U_exact ha (he x hx y hy)]
  unfold phi base
  ring
#print axioms single_exact

end
end MAIS.O4.Endpoint
