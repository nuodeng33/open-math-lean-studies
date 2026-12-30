module

public import LogRank.BrookPlugDrive

/-! Evaluate the finite exponential and its velocity with one initial mark. -/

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

theorem showAt_shift (d : ℕ) (L : R →ₗ[ℝ] ℝ) (x : I → R) (a b : R) :
    showAt d (wordShift L a) x b = showAt d L x (a*b) := by
  simp only [showAt,wordShift_mul L a b]

theorem showAt_initial (d : ℕ) (L : R →ₗ[ℝ] ℝ) (x : I → R) (a : R) :
    showAt d (wordShift L a) x 1 = showAt d L x a := by rw [showAt_shift,mul_one]

theorem response_rscale (A : BranchMap I n) (x y : I → R) (r : ℝ) :
    response A x (r • y) = r • response A x y := by
  funext i
  simp only [response,Pi.smul_apply,smul_mul_assoc,smul_sum,smul_comm r]

theorem liftSeries_one (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (o : I) :
    liftSeries M d r v (showAt d L (tone r v x) 1) o =
      showAt d L (tone r v x) ((r • series M d x) o) := by
  have he : start v⁻¹ (showAt d L (tone r v x) 1) =
      fun i => showAt d L (tone r v x) ((r • x) i) := by
    have hi : (fun _ : I => (1:ℝ))/v = v⁻¹ := by funext i; simp
    simpa only [hi,tint_one] using start_display hx hp hv L (fun _ => 1) r
  rw [liftSeries,he,series,smul_sum,Finset.sum_apply,showAt_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [treat_display hx hp hr hv,response_rscale,response_strand,← Complex.ofReal_inv,
    ← showAt_smul,smul_comm r,Pi.smul_apply]
  rfl

theorem liftSeries_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (o : I) (c : R) :
    liftSeries M d r v (showAt d L (tone r v x) c) o =
      showAt d L (tone r v x) (c * (r • series M d x) o) := by
  rw [← showAt_initial d L _ c,liftSeries_one hx hp hr hv,showAt_shift]

def speed (M : Matrix I (I × I) ℝ) (d : ℕ) (w b : I → ℝ) (x : I → R) : I → R :=
  let u := resolve M d w x (tint b x)
  u + fuse M u (series M d x)

theorem speed_eq (hx : Deep P 1 x) (hp : P^(d+1) = ⊥) (M : Matrix I (I × I) ℝ)
    (w b : I → ℝ) (i : I) :
    speed M d w b x i = tint b x i +
      (1-w i) • fuse M (resolve M d w x (tint b x)) (series M d x) i := by
  have he := resolve_rule M w hx hp (tint b x)
  unfold Responds at he
  have ht := congrFun he i
  rw [Pi.add_apply,tint] at ht
  rw [speed,Pi.add_apply,← ht,sub_smul,one_smul]
  abel

end LogRank.Square.Fast.Brook
