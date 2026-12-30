module

public import LogRank.BrookPlugSeries

/-! The two linear operators use the same observable before the final product. -/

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


variable {r : ℝ} {v : I → ℝ}

theorem surge_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w b : I → ℝ) (o : I) :
    surge M d r w v b (showAt d L (tone r v x) 1) o =
      showAt d L (tone r v x) ((r • speed M d w b x) o) := by
  let u := resolve M d w x (tint b x)
  let E := series M d x
  have he :
      (∑ i, ∑ j, (M o (i,j):ℂ) •
        liftSeries M d r v (showAt d L (tone r v x) ((r • u) i)) j) =
        showAt d L (tone r v x) (fuse M (r • u) (r • E) o) := by
    simp only [E,liftSeries_display hx hp hr hv,fuse,showAt_sum,showAt_smul]
  have hh : ((1-w o)/r) • fuse M (r • u) (r • E) o =
      r • (1-w o) • fuse M u E o := by
    rw [fuse_scale_left,fuse_scale_right,Pi.smul_apply,Pi.smul_apply,smul_smul,smul_smul,
      smul_smul]
    congr 1
    field_simp
  rw [surge]
  dsimp only
  rw [start_display hx hp hv]
  simp only [shift_display hx hp hr hv,resolve_scale]
  rw [he,← showAt_smul,hh,Pi.smul_apply,Pi.smul_apply,speed_eq hx hp,smul_add,
    showAt_add]

theorem liftSeries_smul (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) :
    liftSeries M d r v (showAt d L (tone r v x) 1) =
      fun i => (r:ℂ) • showAt d L (tone r v x) (series M d x i) := by
  funext i
  rw [liftSeries_one hx hp hr hv,Pi.smul_apply,showAt_smul]

theorem surge_smul (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w b : I → ℝ) :
    surge M d r w v b (showAt d L (tone r v x) 1) =
      fun i => (r:ℂ) • showAt d L (tone r v x) (speed M d w b x i) := by
  funext i
  rw [surge_display hx hp hr hv,Pi.smul_apply,showAt_smul]

theorem couple_scale (M : Matrix I (I × I) ℝ) (F G : I → FieldOf I) (a : ℝ) (o : I) :
    couple M (fun i => (a:ℂ) • F i) (fun i => (a:ℂ) • G i) o =
      ((↑(a*a):ℂ)) • couple M F G o := by
  funext z
  simp only [couple,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    Complex.ofReal_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.Square.Fast.Brook
