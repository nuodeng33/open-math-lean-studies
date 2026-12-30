module

public import LogRank.BrookChartSlope

/-! On the diagonal of the transport square the two independently transformed arguments add exactly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def pathArg (M : Matrix I (I × I) ℝ) (d : ℕ) (x y : I → R) (w : I → ℝ) : I → R :=
  x + y + fuse M (series M d (chart M d w x)) (series M d (chart M d w y))

theorem Deep.path (hx : Deep P 1 x) (hy : Deep P 1 y) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (w : I → ℝ) : Deep P 1 (pathArg M d x y w) :=
  (hx.add hy).add ((((hx.chart_pos M d w).series_pos M d).fused
    ((hy.chart_pos M d w).series_pos M d) M).lower (by decide))

theorem path_terminal (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (M : Matrix I (I × I) ℝ) :
    pathArg M d x y (fun _ => 1) = x + y + fuse M x y := by
  rw [pathArg,chart_terminal hx hd hp,chart_terminal hy hd hp]

theorem chart_diagonal [FiniteDimensional ℝ R] (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (h : Law M) (w : I → ℝ) :
    chart M d w (pathArg M d x y w) = chart M d w x + chart M d w y := by
  have hx' := hx.chart_pos M d w
  have hy' := hy.chart_pos M d w
  apply chart_unique (hx.path hy M d w) (hx'.add hy') hd hp
  rw [h.series_add hd hp hx' hy',pathArg]
  calc
    _ = tint w (x-(series M d (chart M d w x)-chart M d w x)) +
        tint w (y-(series M d (chart M d w y)-chart M d w y)) :=
      congrArg₂ (·+·) (chart_fixed hx hd hp M w) (chart_fixed hy hd hp M w)
    _ = _ := by rw [← tint_add]; congr 1; abel

theorem path_tangent [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (h : Law M) {w : ℝ → I → ℝ} {u v : I → R}
    (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hu : Tangent (fun s => chart M d (w s) x) u t) (hu' : Deep P 1 u)
    (hv : Tangent (fun s => chart M d (w s) y) v t) (hv' : Deep P 1 v) :
    let A := series M d (chart M d (w t) x)
    let B := series M d (chart M d (w t) y)
    Tangent (fun s => pathArg M d x y (w s))
      (fuse M (u+fuse M u A) B + fuse M A (v+fuse M v B)) t := by
  have h₁ := hu.series_of h (hx.chart_pos M d _) hu' hd hp
  have h₂ := hv.series_of h (hy.chart_pos M d _) hv' hd hp
  simpa only [zero_add,pathArg] using (Tangent.const (x+y)).add (h₁.fuse_of h₂ M)

end LogRank.Square.Fast.Brook
