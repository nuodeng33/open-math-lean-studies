module

public import LogRank.BrookChart
public import LogRank.BrookSeriesJoin

/-! Recover the original symbol and differentiate the implicit map without a local inverse theorem. -/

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


variable {w : I → ℝ}

theorem chart_unique (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (he : y = tint w (x - (series M d y - y))) : chart M d w x = y := by
  let u := chart M d w x
  have H : ∀ n, Deep P n (u-y) := by
    intro n
    induction n with
    | zero => exact Deep.none _ _
    | succ n ih =>
      have hi := (hx.chart_pos M d w).series_diff hy ih M hd
      have hu : u - y = tint w (-((series M d u-u)-(series M d y-y))) := by
        calc
          _ = tint w (x-(series M d u-u)) - tint w (x-(series M d y-y)) :=
            congrArg₂ (·-·) (chart_fixed hx hd hp M w) he
          _ = _ := by rw [← tint_sub]; congr 1; abel
      rw [hu]
      exact hi.neg.tint_of w
  exact sub_eq_zero.mp ((H _).vanish hp (by omega : d < d+1))

theorem chart_terminal (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (M : Matrix I (I × I) ℝ) :
    series M d (chart M d (fun _ => 1) x) = x := by
  have he := chart_fixed hx hd hp M (fun _ => 1)
  rw [tint_one] at he
  have h₁ := sub_eq_zero.mpr he
  rw [← sub_eq_zero]
  convert h₁ using 1
  abel

theorem chart_terminal_sum [FiniteDimensional ℝ R] (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (h : Law M) :
    chart M d (fun _ => 1) (x + y + fuse M x y) =
      chart M d (fun _ => 1) x + chart M d (fun _ => 1) y := by
  have hu := hx.chart_pos M d (fun _ => 1)
  have hv := hy.chart_pos M d (fun _ => 1)
  apply chart_unique ((hx.add hy).add ((hx.fused hy M).lower (by decide))) (hu.add hv) hd hp
  rw [tint_one,h.series_add hd hp hu hv,chart_terminal hx hd hp,chart_terminal hy hd hp]
  abel

omit [Fintype I] in
theorem tint_mul (u v : I → ℝ) (x : I → R) :
    tint (u*v) x = tint u (tint v x) := by
  funext i
  simp only [tint,Pi.mul_apply,smul_smul]

end LogRank.Square.Fast.Brook
