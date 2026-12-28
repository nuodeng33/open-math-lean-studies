module

public import StructureCompetition.PencilSelection.Spread

/-!
# The actual affine pencil polynomial

For two moving readouts p and q, evaluate the degree-seven
eliminant at p+tq. Coefficients are continuous along the moving
readers, without any hypothesis on the gate operand sizes.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def castGauge (w : Gauge ℝ) : Gauge ℝ[X] :=
  ⟨C w.w₀,C w.w₁,C w.w₂,C w.w₃,C w.w₄,C w.k₁,C w.k₂⟩

def ray (a b : ℝ) : ℝ[X] := C a + X*C b

def onLine (p q : Trace ℝ) : Trace ℝ[X] :=
  ⟨ray p.m q.m,ray p.a q.a,ray p.b q.b,ray p.c q.c,ray p.d q.d,
    ray p.p q.p,ray p.i q.i,ray p.j q.j,ray p.x q.x,ray p.y q.y⟩

def criterion (D : Data) (l : Reader) (p q : ℝ[X]) : ℝ[X] :=
  obstruction (castGauge (gauge D l)) (onLine (trace l p) (trace l q))

theorem criterion_eval (D : Data) (l : Reader) (p q : ℝ[X]) (t : ℝ) :
    (criterion D l p q).eval t =
      obstruction (gauge D l) (trace l (p+C t*q)) := by
  rw [← smul_eq_C_mul]
  simp only [criterion,obstruction,side,eliminate,castGauge,onLine,ray,trace,
    map_add,map_smul,smul_eq_mul,eval_add,eval_sub,eval_mul,
    eval_pow,eval_neg,eval_X,eval_C,eval_ofNat]

theorem spread_ray {a b : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Spread (fun n => ray (a n) (b n)) (ray x y) 1 :=
  ⟨(limit_C ha).add ((limit_const X).mul (limit_C hb)),fun _ => by unfold ray; compute_degree!⟩

variable {B : ℕ → Data} {r : ℕ → Reader} {l : Reader}
  {p q : ℕ → ℝ[X]} {f g : ℝ[X]}

theorem Along.criterion_spread (h : Along B r l) (hp : CoeffLimit p f) (hq : CoeffLimit q g) :
    Spread (fun n => criterion (B n) (r n) (p n) (q n)) (criterion origin l f g) 7 := by
  have hv (i : Label) := spread_ray (h.row i hp) (h.row i hq)
  have ho : CoeffLimit (fun n => (B n).h*(B n).q) (origin.h*origin.q) :=
    h.near.octic.mul h.near.quartic
  have hk := h.near.quartic.mul h.near.quartic
  have hw (i : Label) := spread_C (h.row i ho)
  have hs (i : Label) := spread_C (h.row i hk)
  have ha := spread_side (hv .rowM) (hv .rowA) (hv .rowB) (hv .rowC)
    (hv .rowP) (hv .rowI) (hv .rowX) (hw .rowP) (hw .rowI) (hw .rowX) (hs .rowX)
  have hb := spread_side (hv .rowM) (hv .rowA) (hv .rowB) (hv .rowD)
    (hv .rowP) (hv .rowJ) (hv .rowY) (hw .rowP) (hw .rowJ) (hw .rowY) (hs .rowY)
  exact spread_eliminate (hv .rowM) ha hb

theorem Along.vanish (h : Along B r l) (hp : CoeffLimit p f)
    (he : ∀ᶠ n in atTop, oneProduct (B n).v (p n)) :
    obstruction (gauge origin l) (trace l f) = 0 := by
  have hc := (h.criterion_spread hp (limit_const 0)).limit 0
  have heq (D : Data) (i : Reader) (x : ℝ[X]) :
      (criterion D i x 0).coeff 0 = obstruction (gauge D i) (trace i x) := by
    simpa only [coeff_zero_eq_eval_zero,mul_zero,add_zero] using criterion_eval D i x 0 0
  simp only [heq] at hc
  have hn : (fun n => obstruction (gauge (B n) (r n)) (trace (r n) (p n))) =ᶠ[atTop]
      (fun _ => (0:ℝ)) := by
    filter_upwards [he,h.moving] with n hv hm
    exact hm.vanish hv
  exact tendsto_nhds_unique (hc.congr' hn) tendsto_const_nhds

theorem Reads.origin_criterion (h : Reads origin l) :
    criterion origin l A G = 16*X*(1+X^2)^3 := by
  have h₁ : castGauge (centerGauge (R := ℝ)) = centerGauge := by
    simp [castGauge,centerGauge]
  have h₂ : onLine (centerTrace (1:ℝ) 0 (-(1/4))) (centerTrace 0 1 0) =
      centerTrace 1 X (C (-(1/4:ℝ))) := by
    simp [onLine,centerTrace,ray,map_ofNat]
  have h₃ : (4:ℝ[X])*C (-(1/4:ℝ)) = -1 := by
    rw [← show C (4:ℝ) = (4:ℝ[X]) by rw [map_ofNat],← map_mul]
    norm_num
  rw [criterion,h.center_gauge,h.trace_A,h.trace_G,h₁,h₂,center_formula,mul_one,h₃]
  ring

end
end StructureCompetition.PencilSelection
