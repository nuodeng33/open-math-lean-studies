module

public import LogRank.GradeEmbed

/-! Only the measured leg needs the asymmetric dilation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


open Compression Rounds Square
variable [Fintype Z] [Fintype L] [Fintype I] [Fintype V]
    {D t' : ℝ} (w : Z → ℕ) (G₀ : ℕ)

theorem projected_loss (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (P : Matrix V (Key Z d × I) ℝ) (hp : ∀ i, G.col i ∈ pos w G₀ z x)
    (ho : Moment.opLE (F₀ (d := d) w G₀ z x * spun P) t') :
    Angle.mass (bundle G P) ≤ t'^2 * Angle.mass G := by
  have hu : F₀ (d := d) w G₀ z x * G = G := by
    ext a i
    exact congrFun (F₀_fix w G₀ z x (hp i)) a
  have hf : Gᵀ * F₀ (d := d) w G₀ z x = Gᵀ := by
    simpa only [transpose_mul,F₀_symm] using congrArg transpose hu
  have he : Cost (F₀ (d := d) w G₀ z x * spun P) (t'^2) := ho
  have ht := he.right_mul (sq_nonneg t') Gᵀ
  rwa [← Matrix.mul_assoc,hf,Angle.mass_trans,← bundle_mass] at ht

theorem transition (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (H : Matrix (Key V d) L ℝ) (Q : Op V d)
    (M : Matrix (Key V d) (Key Z d × I) ℝ)
    (hG : Moment.Contractive G) (hc : Moment.Contractive H)
    (hp : ∀ i, G.col i ∈ pos w G₀ z x) (s : ℕ) (hD : 1 ≤ D) (hs : (s:ℝ) ≤ D)
    (ho : Moment.opLE (F₀ (d := d) w G₀ z x * spun (Q * M)) t') :
    Square.measure (damp V d D * H) (bundle G M) s ≤
      2 * (Square.measure (damp V d D * H) (M - Q*M) s + t'^2 * Angle.mass G) := by
  let H' := damp V d D * H
  have hh := (scale_price hD s hs H hc (bundle G (Q*M))).trans
    (projected_loss w G₀ z x G (Q*M) hp ho)
  have he := measure_add H' (bundle G (M-Q*M)) (bundle G (Q*M)) s
  rw [← bundle_add,sub_add_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (measure_bundle G _ H' s hG) hh) (by norm_num))

end LogRank.Grade
