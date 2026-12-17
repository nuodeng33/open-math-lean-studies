module

public import O5ExponentialModeIntegration

@[expose] public section

/-! Derive the normalized path length inequality using only the scalar
Lipschitz FTC on compact intervals and a unit functional in the endpoint
direction. This is the actual finite-dimensional norm. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integral_arc_length_of_ae_deriv {γ : ℝ → E} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hL : LipschitzOnWith K γ (Icc a b))
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt γ (deriv γ t) t)
    (hi : IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  by_cases he : γ a = γ b
  · rw [he,dist_self]
    exact intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _)
  let w := γ b-γ a
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  let u := unit w
  let l : E →L[ℝ] ℝ := innerSL ℝ u
  let f (t : ℝ) : ℝ := l (γ t)
  let fd (t : ℝ) : ℝ := l (deriv γ t)
  have hF : LipschitzOnWith (‖l‖₊*K) f (Icc a b) := l.lipschitz.comp_lipschitzOnWith hL
  have hf : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt f (fd t) t :=
    hd.mono fun t ht ha => l.hasFDerivAt.comp_hasDerivAt t (ht ha)
  obtain ⟨hfi,hFTC⟩ := MAIS.SelectionSlowTime.integral_eq_sub_of_lipschitzOn hab hF hf
  have hfBound (t : ℝ) : fd t ≤ ‖deriv γ t‖ := by
    have h := abs_real_inner_le_norm u (deriv γ t)
    rw [show ‖u‖ = 1 from norm_unit hw,one_mul] at h
    exact (le_abs_self _).trans h
  have hDist : f b-f a = dist (γ a) (γ b) := by
    change l (γ b) - l (γ a) = _
    rw [← map_sub]
    change inner ℝ (unit w) w = _
    rw [unit,real_inner_smul_left,real_inner_self_eq_norm_sq,dist_comm,dist_eq_norm]
    change ‖w‖⁻¹*‖w‖^2 = ‖w‖
    field_simp [norm_ne_zero_iff.mpr hw]
  rw [← hDist,← hFTC]
  apply intervalIntegral.integral_mono_on hab hfi hi
  exact fun t _ => hfBound t

#print axioms integral_arc_length_of_ae_deriv
end
end MAIS.O5ExponentialAngular
