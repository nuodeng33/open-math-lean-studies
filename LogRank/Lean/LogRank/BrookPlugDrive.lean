module

public import LogRank.BrookPlug
public import LogRank.BrookObservableSlope

/-! One time derivative in chart coordinates coincides with the polynomial driver. -/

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

theorem start_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ) (a : I → ℝ) (r : ℝ) :
    start (a/v) (showAt d L (tone r v x) 1) =
      fun i => showAt d L (tone r v x) ((r • tint a x) i) := by
  funext i
  rw [start,part_showAt (hx.tone _ _) hp,one_mul,← showAt_smul,tone_unpack,
    Pi.smul_apply,tint,smul_smul,smul_smul,Pi.div_apply]
  congr 2
  field_simp [hv i]

theorem fire_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (u : I → R) :
    fire M d w (nozzle r v) v (fun i => showAt d L (tone r v x) ((r • u) i)) =
      marks d L (tone r v x) 1 (tone r v (resolve M d w x u)) := by
  refine sum_congr rfl fun i _ => ?_
  rw [shift_display hx hp hr hv,← showAt_smul,one_mul,resolve_scale,
    Pi.smul_apply,smul_smul,tone_unpack,mul_comm (v i) r]

theorem driver_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w b a : I → ℝ) :
    driver M d r w v b a (showAt d L (tone r v x) 1) =
      marks d L (tone r v x) 1
        (tone r (a*v) x + tone r v (resolve M d w x (tint b x))) := by
  rw [driver,start_display hx hp hv,fire_display hx hp hr hv,countOp,marks,marks,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [start,part_showAt (hx.tone _ _) hp,← showAt_smul,← mul_add,one_mul,one_mul,
    one_mul,Pi.add_apply,showAt_add,tone_unpack,tone_unpack,tone_unpack,smul_smul,Pi.mul_apply,
    mul_left_comm]

variable [FiniteDimensional ℝ R]

theorem chart_drift (hd : 0 < d) (hp : P^(d+1) = ⊥) (h : Law M)
    (hx : Deep P 1 x) {w : ℝ → I → ℝ} {b : I → ℝ}
    (hw : ∀ i, HasDerivAt (fun s => w s i) ((b*w t) i) t) :
    Tangent (fun s => chart M d (w s) x)
      (resolve M d (w t) (chart M d (w t) x) (tint b (chart M d (w t) x))) t := by
  obtain ⟨z,hz,_,he⟩ := chart_tangent hd hp h (Tangent.const x) hw
    (fun _ => hx) (Deep.zero _ _)
  have hz' : tint (w t) (0:I → R) = 0 := by funext i; simp [tint]
  rw [hz',add_zero] at he
  rw [← he.unique (resolve_rule M (w t) (hx.chart_pos M d _) hp _) hp
    (hx.chart_pos M d _)]
  exact hz

end LogRank.Square.Fast.Brook
