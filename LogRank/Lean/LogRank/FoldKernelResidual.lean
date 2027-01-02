module

public import LogRank.FoldKernel
public import LogRank.TraceCapClose

/-! The padded residual has a full Hilbert-Schmidt bound before compression. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Grade.TraceCap Square Square.Fast
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D j G : ℕ} {w : Z → ℕ} {r : Z → ℝ}
    {z : X → Z → ℝ} {x : X} {v : Key Z D → ℝ} {ε : ℝ}

theorem hankel_residual_mass (p : d ≤ j) (h : j ≤ D) (hj : j+j ≤ D)
    (hv : v ∈ broad w (2*G) z x) :
    Angle.mass ((1-F₀ (d := j) w G z x) * keyPad Z p * hankel (truncate (p.trans h) (low w G v))) ≤
      ((D:ℝ)+1)*en (missed w G d v) := by
  let R := 1-F₀ (d := j) w G z x
  have hr : Moment.Contractive R := by
    intro u
    rw [Moment.test,show R = 1-F₀ (d := j) w G z x from rfl,sub_mulVec,one_mulVec]
    exact proj_residual (F₀_symm ..) (F₀_idem ..) u
  have hp : R * (snapshot h v * (keyPad Z p * screen w G d)) = 0 := by
    have he := keeps p h hj hv
    simp only [Matrix.mul_assoc] at he
    unfold R
    rw [Matrix.sub_mul,Matrix.one_mul,he,sub_self]
  rw [Matrix.mul_assoc,screened_snapshot p h,Matrix.sub_mul (snapshot h v),Matrix.mul_sub,
    hp,zero_sub]
  rw [show ∀ A : Matrix (Key Z j) (Key Z d) ℝ, Angle.mass (-A) = Angle.mass A from
    fun A => by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq]]
  have hs := deep_comp (keyPad_short Z p) (screen_short (w := w) (W := G) (j := d))
  apply ((cost_one hr).frobenius _).trans
  rw [one_mul]
  apply ((cost_one hs).right_mul zero_le_one _).trans
  rw [one_mul]
  exact (snapshot_mass _ _).trans (hankel_mass _)

theorem paddedCap_residual (p : d ≤ j) (h : j ≤ D) (hj : j+j ≤ D)
    (hv : attenuate r v ∈ broad w (2*G) z x) :
    Angle.mass ((1-F₀ (d := j) w G z x) * paddedCap p (p.trans h) w G r v) ≤
      ((4:ℝ)^d)^2 * (((D:ℝ)+1)*en (missed w G d (attenuate r v))) := by
  unfold paddedCap cap
  rw [Matrix.mul_assoc (keyPad Z p),down_kernel,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (Sobolev.up_cost.right_mul (by positivity) _).trans
    (mul_le_mul_of_nonneg_left (hankel_residual_mass p h hj hv) (sq_nonneg _))

theorem paddedCap_scaled (p : d ≤ j) (h : j ≤ D) (hj : j+j ≤ D)
    (hr : Scaled r w G d D ε) (hv : attenuate r v ∈ broad w (2*G) z x) (hn : en v ≤ 1) :
    Angle.mass ((1-F₀ (d := j) w G z x) * paddedCap p (p.trans h) w G r v) ≤
      ((4:ℝ)^d * ε)^2 := by
  rw [mul_pow]
  exact (paddedCap_residual p h hj hv).trans
    (mul_le_mul_of_nonneg_left (tail hr v hn) (sq_nonneg _))

end LogRank.Fold
