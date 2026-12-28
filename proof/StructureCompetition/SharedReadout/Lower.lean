module

public import StructureCompetition.SharedReadout.Model

/-!
# A finite-library penalty for arbitrary readout families

No common prefix is assumed. The supporting unit vector of the
residual is obtained from a maximizer and a real Riesz representative.
The proof works also when some competitors have different dimensions.
Source: SHARED-READOUT.md §1, lines 36–49.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout

open Real Set
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]

theorem unit_maximizer (L : E →L[ℝ] F) (hL : 0 < ‖L‖) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖L x‖ = ‖L‖ := by
  have he : ∃ y : E, L y ≠ 0 := by
    by_contra! h
    have hz : L = 0 := by ext y; exact h y
    exact (norm_pos_iff.mp hL) hz
  obtain ⟨y,hy⟩ := he
  have hn : y ≠ 0 := fun h => hy (by rw [h,map_zero])
  have hne : (Metric.sphere (0:E) 1).Nonempty :=
    ⟨‖y‖⁻¹ • y, by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℝ) hn⟩
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hne L.continuous.norm.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hx
  refine ⟨x,hx,le_antisymm (by simpa only [hx,mul_one] using L.le_opNorm x) ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (L x))
  intro v hv
  exact hm (by simpa only [Metric.mem_sphere,dist_zero_right] using hv)

/-- The slab loss is dominated pointwise by the actual residual.
An extremal right normal exists for any nonzero linear map. -/
theorem supporting_normal (L : E →L[ℝ] F) (hL : 0 < ‖L‖) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ x : E, ‖L‖ * |⟪v,x⟫| ≤ ‖L x‖ := by
  obtain ⟨w,hw,he⟩ := unit_maximizer L hL
  let q := (innerSL ℝ (L w)).comp L
  let u := (InnerProductSpace.toDual ℝ E).symm q
  have hu (x : E) : ⟪u,x⟫ = ⟪L w,L x⟫ := InnerProductSpace.toDual_symm_apply
  have lower : ‖L‖^2 ≤ ‖u‖ := by
    have h := abs_real_inner_le_norm u w
    rwa [hu,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),hw,mul_one,he] at h
  have hn := (sq_pos_of_pos hL).trans_le lower
  refine ⟨‖u‖⁻¹ • u,norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hn),fun x => ?_⟩
  rw [real_inner_smul_left,hu,abs_mul,abs_of_pos (inv_pos.mpr hn),← div_eq_inv_mul,
    ← mul_div_assoc,div_le_iff₀ hn]
  have hh := abs_real_inner_le_norm (L w) (L x)
  rw [he] at hh
  calc
    _ ≤ ‖L‖ * (‖L‖ * ‖L x‖) := mul_le_mul_of_nonneg_left hh hL.le
    _ = ‖L x‖ * ‖L‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (norm_nonneg _)

variable {W : Space E} {A : Set (Space E)} {k : ℕ} {δ : ℝ}

/-- A single target witnesses the lower bound for every competitor
simultaneously, with its individual largest singular value. -/
theorem hard_target (W : Space E) (hk : 0 < k) (T : Fin k → Space E)
    (hT : ∀ i, 0 < ‖residual W (T i)‖) :
    ∃ x : W, ‖x‖ = 1 ∧
      ∀ i, ‖residual W (T i)‖ * sin (radius k) ≤ loss (T i) x := by
  choose v hv h using fun i => supporting_normal _ (hT i)
  obtain ⟨x,hx,hv'⟩ := equal_zones hk v hv
  refine ⟨x,hx,fun i => ?_⟩
  rw [← norm_residual]
  exact (mul_le_mul_of_nonneg_left (hv' i) (hT i).le).trans (h i x)

theorem worst_lower (W : Space E) (hk : 0 < k) (T : Fin k → Space E) (hδ : 0 < δ)
    (hT : ∀ i, δ ≤ ‖residual W (T i)‖) :
    δ * sin (radius k) ≤ worst W T := by
  obtain ⟨x,hx,h⟩ := hard_target W hk T (fun i => hδ.trans_le (hT i))
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  refine (le_ciInf ?_).trans (chooseLoss_le_worst hk T x hx)
  exact fun i => (mul_le_mul_of_nonneg_right (hT i) (sin_radius_pos hk).le).trans (h i)

/-- Equation (1), lower estimate. The prescribed family may have
no shared subspace and need not be closed. -/
theorem width_lower (hA : A.Nonempty) (hk : 0 < k) (W : Space E) :
    width W A 1 * sin (radius k) ≤ width W A k := by
  rcases (width_nonneg W A 1).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact width_nonneg _ _ _
  let : Nonempty A := hA.to_subtype
  refine le_ciInf fun T => worst_lower W hk _ h ?_
  exact fun i => width_one_le_norm W (T i).property

theorem width_pos (hA : A.Nonempty) (hk : 0 < k) (h : 0 < width W A 1) :
    0 < width W A k :=
  (mul_pos h (sin_radius_pos hk)).trans_le (width_lower hA hk W)

end StructureCompetition.SharedReadout
