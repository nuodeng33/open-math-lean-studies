module

public import LogRank.SymmetricPrediction

/-! A Gram bound on a finite list gives a linear map on the full
coordinate space. The map vanishes off the span of the input rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Matrix

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

private theorem gram_form (V : Matrix X I ℝ) (u : X → ℝ) :
    u ⬝ᵥ (V * Vᵀ) *ᵥ u = (Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]

private theorem proj_bound (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (v : I → ℝ) : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
  have he : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ P *ᵥ v := by
    simpa only [hs,hi] using (gram_form P v).symm
  have hn := Angle.nn (v - P *ᵥ v)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,he,dotProduct_comm (P *ᵥ v) v,
    sub_self,sub_zero] at hn
  exact he.le.trans (sub_nonneg.mp hn)

theorem lifting (V : Matrix X I ℝ) (W : Matrix X J ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : (a • (V * Vᵀ) - W * Wᵀ).PosSemidef) :
    ∃ L : Matrix J I ℝ, (∀ v : I → ℝ, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v)) ∧
      ∀ x, L *ᵥ (V x) = W x := by
  classical
  have bound (u : X → ℝ) :
      (Wᵀ *ᵥ u) ⬝ᵥ (Wᵀ *ᵥ u) ≤ a * ((Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u)) := by
    have hh : 0 ≤ u ⬝ᵥ (a • (V * Vᵀ) - W * Wᵀ) *ᵥ u := by
      simpa only [star_trivial] using h.dotProduct_mulVec_nonneg u
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
      gram_form,gram_form] at hh
    exact sub_nonneg.mp hh
  obtain ⟨R,hs,hr⟩ := Angle.projection Vᵀ
  have hi : (Vᵀ * R) * (Vᵀ * R) = Vᵀ * R := by rw [← Matrix.mul_assoc,hr]
  refine ⟨Wᵀ * R,?_,?_⟩
  · intro v
    rw [← mulVec_mulVec]
    apply (bound (R *ᵥ v)).trans
    rw [mulVec_mulVec]
    exact mul_le_mul_of_nonneg_left (proj_bound _ hs hi v) ha
  intro x
  have hx : (Vᵀ * R) *ᵥ (V x) = V x := congrArg (fun B => B.col x) hr
  have hv : Vᵀ *ᵥ (R *ᵥ V x - Pi.single x 1) = 0 := by
    rw [mulVec_sub,mulVec_mulVec,hx,mulVec_single_one]
    exact sub_self _
  have hw := bound (R *ᵥ V x - Pi.single x 1)
  rw [hv,zero_dotProduct,mul_zero] at hw
  have hz := dotProduct_self_eq_zero.mp (le_antisymm hw (Angle.nn _))
  rw [mulVec_sub,mulVec_mulVec,mulVec_single_one] at hz
  exact sub_eq_zero.mp hz

end LogRank.Halo
