import KSFinalBoost

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def equivariant (A : QMat → QMat) := ∀ t : ℚ, 0 < t → ∀ X,
  A (transport t X) = transport t (A X)

theorem scaled_of_equivariant (A : QMat → QMat) (h : equivariant A) :
    euclidean.pairedScaling plus minus A := by
  intro t ht
  have h1 := transport_directions t
  have h2 := transport_directions t⁻¹
  constructor
  · rw [← h1.1,h t ht,transport_adj,h1.2,map_smul,LinearMap.smul_apply,smul_eq_mul]
  · rw [inv_inv] at h2
    rw [← h2.2,h _ (inv_pos.mpr ht),transport_adj,h2.1,
      map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem scaled_of_unmarked (A : O) (h : A ∈ unmarked) : euclidean.pairedScaling plus minus A := by
  obtain ⟨ha,hb⟩ := no_cross A h
  intro t _
  rw [map_smul,map_smul,map_smul,map_smul,ha,hb,smul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

def nonlinearError (A : QMat → QMat) (d e : ℚ) : Prop :=
  ∀ x : QMat, euclidean.sq (A x - wanted d x) ≤ e^2 * euclidean.sq x

theorem midpoint_equivariant : equivariant fun X => (2:ℚ)⁻¹ • X := by
  intro t _ X
  rw [map_smul]

/-- The same exact barrier even with no linearity, boundedness,
    continuity or homogeneity imposed on the estimator itself. -/
theorem nonlinear_threshold {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    ((∃ A : QMat → QMat, euclidean.pairedScaling plus minus A ∧ nonlinearError A d e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A : QMat → QMat, equivariant A ∧ nonlinearError A d e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) := by
  have h := null_model hd
  have hl (A : QMat → QMat) (ha : euclidean.pairedScaling plus minus A)
      (hb : nonlinearError A d e) := h.scaling_lower A ha e he hb
  have hu (hh : Energy.factor d / 2 ≤ e) : nonlinearError (fun X => (2:ℚ)⁻¹ • X) d e :=
    h.half_upper e hh
  exact ⟨⟨fun ⟨A,ha,hb⟩ => hl A ha hb,
      fun hh => ⟨_,scaled_of_equivariant _ midpoint_equivariant,hu hh⟩⟩,
    ⟨fun ⟨A,ha,hb⟩ => hl A (scaled_of_equivariant _ ha) hb,
      fun hh => ⟨_,midpoint_equivariant,hu hh⟩⟩⟩

end Actual

end
end KSFinal
