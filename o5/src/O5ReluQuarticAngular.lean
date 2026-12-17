module

public import O5ReluQuarticPhysical
public import MAISSelectionAngularVelocity

@[expose] public section

/-! Projecting the actual normalized face equation gives the angular
equation of manuscript (9), with fifth-order physical jet divided
by radius so the angular remainder is O(s²). -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.SelectionAngularVelocity
open MAIS.O5ExponentialAngular

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_face_quartic_angular (rate : ℝ) (b : GateMask I G) (j : E →L[ℝ] Params I G)
    (hm : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y) :
    let A := faceOperator b j
    let P := quarticPullback tableLoss (faceBilinear b j)
    ∃ R > 0, ∃ K ≥ 0, ∀ (r : ℝ) (x w : E), 0 < r → ‖x‖ = 1 →
      ClosedAt b (j (r • x)) → (∀ v, Tangent (j (r • x)) (j v)) →
      -euclideanCovector (j w) ∈ clarke rate (j (r • x)) →
      ‖quadratic (faceBilinear b j) (r • x)‖ < R →
      ‖tangentProjector x (r⁻¹ • w)-(2:ℝ) • (A x-ray A x • x)+
          r^2 • tangentProjector x (gradient P x)‖ ≤ K*r^4 := by
  dsimp only
  let A := faceOperator b j
  let P := quarticPullback tableLoss (faceBilinear b j)
  obtain ⟨R,hR,K,hK,hV⟩ := actual_face_quartic_velocity rate b j hm
  refine ⟨R,hR,K,hK,?_⟩
  intro r x w hr hx hc ht hcl hSmall
  let T := tangentProjector x
  let E₀ := w-(2*r) • (A x-rate • x)+r^3 • gradient P x
  have hE₀ : ‖E₀‖ ≤ K*r^5 := hV r x w hr hx hc ht hcl hSmall
  have hxT : T x = 0 := by
    change tangentProjector x x = 0
    rw [tangentProjector_apply,real_inner_self_eq_norm_sq,hx,one_pow,one_smul,sub_self]
  have hAT : T (A x) = A x-ray A x • x := tangentProjector_apply x (A x)
  have hAB : r⁻¹*(2*r) = 2 := by field_simp [hr.ne']
  have hCB : r⁻¹*r^3 = r^2 := by field_simp [hr.ne']
  have hErr : T (r⁻¹ • E₀) =
      T (r⁻¹ • w)-(2:ℝ) • (A x-ray A x • x)+r^2 • T (gradient P x) := by
    unfold E₀
    rw [smul_add,smul_sub,smul_smul,smul_smul,hAB,hCB,map_add,map_sub,map_smul,map_smul,
      map_sub,map_smul,hxT,smul_zero,sub_zero,hAT,map_smul T]
  change ‖T (r⁻¹ • w)-(2:ℝ) • (A x-ray A x • x)+r^2 • T (gradient P x)‖ ≤ _
  rw [← hErr]
  calc
    _ ≤ ‖r⁻¹ • E₀‖ := tangentProjector_norm_le hx _
    _ = r⁻¹*‖E₀‖ := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    _ ≤ r⁻¹*(K*r^5) := mul_le_mul_of_nonneg_left hE₀ (inv_nonneg.mpr hr.le)
    _ = _ := by field_simp [hr.ne']

#print axioms actual_face_quartic_angular
end
end MAIS.O5ResonantTaylor
