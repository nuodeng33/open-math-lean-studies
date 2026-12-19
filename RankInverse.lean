module

public import RankFit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

theorem perturb (H : Columns V U C e h) (Hrank : RankAt V s)
    (he : 0 ≤ e) (hsmall : Real.sqrt m * e ≤ s/2) (x : Code m) :
    s/2 * ‖(WithLp.toLp 2 x:Ambient m)‖ ≤ ‖fit U (mul C x)‖ := by
  have h₁ := error H x
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (one_two x) he)
  have h₃ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (WithLp.toLp 2 x : Ambient m))
  have h₄ := norm_add_le (fit V x - fit U (mul C x)) (fit U (mul C x))
  rw [sub_add_cancel] at h₄
  have hr : s * ‖(WithLp.toLp 2 x : Ambient m)‖ ≤ ‖fit V x‖ := Hrank x
  linarith

theorem invertible (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hsmall : Real.sqrt m * e ≤ s/2) :
    Function.Bijective (mul C) := by
  have hi : Function.Injective (mul C) := by
    intro x y hxy
    have h := perturb H Hrank he hsmall (x-y)
    rw [map_sub,hxy,sub_self,show fit U 0 = 0 by simp [fit],norm_zero] at h
    have hh := nonpos_of_mul_nonpos_right h (half_pos hs)
    have ht := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    exact sub_eq_zero.mp (congrArg WithLp.ofLp ht)
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

def coeff (m : ℕ) (h s : ℝ) := ((2 : ℕ) : ℝ)*Real.sqrt m*h/s

theorem inv_estimate (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (z : Code m) : |mass z| ≤ coeff m h s * ‖fit U z‖ := by
  obtain ⟨x,rfl⟩ := (invertible H Hrank hs he hsmall).2 z
  apply (total_bound H x).trans
  apply (mul_le_mul_of_nonneg_left (one_two x) hh).trans
  have ht := mul_le_mul_of_nonneg_left (perturb H Hrank he hsmall x)
    (show 0 ≤ coeff m h s by unfold coeff; positivity)
  apply le_trans _ ht
  rw [← mul_assoc,← mul_assoc,coeff]
  norm_num only [Nat.cast_ofNat]
  rw [show 2*Real.sqrt m*h/s*(s/2) = h*Real.sqrt m by field_simp]

theorem discrepancy (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (hx : 0 ≤ x) (z : Code m) :
    mass (mul C x) ≤ mass z + coeff m h s * (e * mass x + ‖fit V x - fit U z‖) := by
  have h₁ := error H x
  rw [lmass hx] at h₁
  have hc : 0 ≤ coeff m h s := by unfold coeff; positivity
  have h₂ := norm_add_le (fit U (mul C x)-fit V x) (fit V x-fit U z)
  rw [sub_add_sub_cancel, norm_sub_rev (fit U (mul C x)) (fit V x)] at h₂
  have ht := inv_estimate H Hrank hs he hh hsmall (mul C x - z)
  rw [show fit U (mul C x - z) = fit U (mul C x) - fit U z from
    map_sub (synth U) _ _,show mass (mul C x - z) = mass (mul C x) - mass z from
    map_sub (total m) _ _] at ht
  rw [add_comm,← sub_le_iff_le_add]
  exact (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (add_le_add h₁ le_rfl)) hc))

/-- Pointwise supporting-line bound on the square root avoids measurable
selection of minimizers in the mass integration. -/
theorem point_cost (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (hl : 0 < lam) (hx : 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    mass (mul C x) ≤ loss lam (fit V x) U / lam +
      coeff m h s * (e * mass x + (t/2 + loss lam (fit V x) U / t)) := by
  obtain ⟨z,hz⟩ := min_exists hl (fit V x) U
  have hc : 0 ≤ coeff m h s := by unfold coeff; positivity
  apply (discrepancy H Hrank hs he hh hsmall hx z).trans
  rw [← hz.2,cost]
  apply add_le_add
  · rw [le_div_iff₀ hl]; nlinarith
  apply mul_le_mul_of_nonneg_left _ hc
  apply add_le_add le_rfl
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [sq_nonneg (‖fit V x - fit U z‖ - t),mul_nonneg hl.le (mass_nonneg hz.1)]

#print axioms point_cost

end Rank
end Dictionary
