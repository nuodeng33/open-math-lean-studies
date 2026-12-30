module

public import LogRank.BrookSeriesSlope

/-! The implicit change of coordinates stabilizes after finitely many iterations. -/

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


def tint (w : I → ℝ) (x : I → R) : I → R := fun i => (w i) • x i

omit [Fintype I] in
theorem tint_add (w : I → ℝ) (x y : I → R) : tint w (x+y) = tint w x + tint w y := by
  funext i
  simp [tint,smul_add]

omit [Fintype I] in
theorem tint_sub (w : I → ℝ) (x y : I → R) : tint w (x-y) = tint w x - tint w y := by
  funext i
  simp [tint,smul_sub]

omit [Fintype I] in
@[simp] theorem tint_one (x : I → R) : tint (fun _ => 1) x = x := by
  funext i
  simp [tint]

omit [Fintype I] in
theorem Deep.tint_of (h : Deep P n x) (w : I → ℝ) : Deep P n (tint w x) :=
  fun i => h.scale (w i) i

theorem Tangent.tint_of {a : ℝ → I → R} {w : ℝ → I → ℝ} {w' : I → ℝ}
    (ha : Tangent a x t) (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t) :
    Tangent (fun s => tint (w s) (a s)) (tint w' (a t) + tint (w t) x) t :=
  Tangent.of_pi fun i => (ha.coord i).smul (hw i)

def build (M : Matrix I (I × I) ℝ) (d : ℕ) (w : I → ℝ) (x : I → R) : ℕ → I → R
  | 0 => 0
  | n+1 =>
    let u := build M d w x n
    tint w (x - (series M d u - u))

def chart (M : Matrix I (I × I) ℝ) (d : ℕ) (w : I → ℝ) (x : I → R) :=
  build M d w x d

theorem Deep.build_pos (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w : I → ℝ) (n : ℕ) : Deep P 1 (build M d w x n) := by
  induction n with
  | zero => exact Deep.zero _ _
  | succ n ih => exact (hx.sub ((ih.series_pos M d).sub ih)).tint_of _

theorem Deep.chart_pos (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w : I → ℝ) : Deep P 1 (chart M d w x) :=
  hx.build_pos M d w d

theorem build_step (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (hd : 0 < d)
    (w : I → ℝ) (n : ℕ) :
    Deep P (n+1) (build M d w x (n+1) - build M d w x n) := by
  induction n with
  | zero => exact (hx.build_pos M d w 1).sub (hx.build_pos M d w 0)
  | succ n ih =>
    have he := ((hx.build_pos M d w (n+1)).series_diff (hx.build_pos M d w n) ih M hd)
    let u := build M d w x (n+1)
    let v := build M d w x n
    change Deep P _ (tint w (x-(series M d u-u)) - tint w (x-(series M d v-v)))
    rw [← tint_sub,show x-(series M d u-u) - (x-(series M d v-v)) =
      -((series M d u-u) - (series M d v-v)) by abel]
    exact he.neg.tint_of w

theorem chart_fixed (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) :
    chart M d w x = tint w (x - (series M d (chart M d w x) - chart M d w x)) :=
  (sub_eq_zero.mp ((build_step hx M hd w d).vanish hp (by omega))).symm

end LogRank.Square.Fast.Brook
