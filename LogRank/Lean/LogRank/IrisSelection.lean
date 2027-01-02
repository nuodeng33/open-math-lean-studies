module

public import LogRank.IrisPhysical
public import LogRank.IrisCover
public import LogRank.MicaSelect

/-! A residual first derivative of the moving field is controlled by the selected packet plus the spectral tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {c δ ξ a D : ℝ} {T : Type} [Fintype T] {τ : T → ℝ}
    {u : Coef Z d} {P : Op Z d} {N j n : ℕ} {old F : T → Op Z d}
    {z : Fin n → Mica.Ray u N j}

open Mica Real

theorem axisCov_pos (U V : Op Z d) (w : Axis Z d → ℝ) :
    (axisCov U V w).PosSemidef := by
  rw [axisCov,cov,← conjTranspose_eq_transpose_of_trivial (fromCols U V * diagonal w)]
  exact posSemidef_self_mul_conjTranspose _

private def unity (I : Type) : Matrix I I ℝ := 1

private theorem unity_eq (I : Type) [DecidableEq I] : unity I = 1 := by
  ext i j
  by_cases h : i = j <;> simp [unity,Matrix.one_apply,h]

theorem selected_slot (h : Selected u g P α ε N j ξ D τ old F z a)
    (ho : Fixed old) (i : T) (hD : 0 < D)
    (hf : en (dilate ((d:ℝ)*α) g) ≤ 1)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (ha : 1 ≤ α) (hc : 1 ≤ c)
    (he : 0 ≤ δ) (he' : δ ≤ 1)
    (hh : (c • (old i + F i) + δ • (1 : Op Z d) - axisCov U V w).PosSemidef)
    (x : Coef Z d) (hx : en x ≤ 1) (hfix : Arc.G u N j *ᵥ x = x)
    (hr' : r = √(d:ℝ)*α) :
    r^2 * sqMean d (slot g r U V w v (x - F i *ᵥ x)) ≤
      2^(15*d) * (c^d * (4 * budget T d ξ * τ i *
        Mica.score d ξ (physicalPacket r g) (old i + F i) / D) +
        d*δ * (d * (2*c+1)^d * exp (2*(d:ℝ)))) := by
  have hr : r^2 = d*α^2 := by rw [hr',mul_pow,sq_sqrt (by positivity)]
  rw [← unity_eq] at hh
  let y := x - F i *ᵥ x
  have hy : en y ≤ 1 := ((h.filters i).drop x).trans hx
  have ht : ((2:ℝ) • unity (Key Z d) - (old i + F i)).PosSemidef := by
    rw [two_smul,show ∀ a b c : Op Z d, a+a-(b+c) = (a-b)+(a-c) from
      fun _ _ _ => by abel]
    exact (ho.rest i).add (h.filters.fixed.rest i)
  apply (physical_response hu hv hw hz hr ha g y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (response_cover ((ho.pos i).add (h.filters.fixed.pos i)) (axisCov_pos U V w)
    ht hc he he' hh (physicalPacket r g) d y).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [le_div_iff₀ hD,mul_comm,hr']
    exact h.unresolved i x hx hfix
  have hb : upper d 0 (physicalPacket r g) ≤ exp (2*(d:ℝ)) := by
    rw [hr']
    exact bare_upper hf ha zero_le_one
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (en_nn _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hy) (by positivity))

end LogRank.Iris
