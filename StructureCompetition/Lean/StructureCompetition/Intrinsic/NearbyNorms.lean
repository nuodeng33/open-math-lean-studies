module

public import StructureCompetition.Intrinsic.HausdorffMenus

/-! Multiplicative conic bounds in both directions and strictness under nearby norms. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace FiniteMenus
open WithNorm
variable {X ι : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [Nontrivial X] [Nonempty ι] {B : ι → Set X}
  (ne : ∀ i, (B i).Nonempty) (cone : ∀ i (t : ℝ), 0 ≤ t → ∀ x ∈ B i, t • x ∈ B i)
  {N N' : RealNorm X} {c C : ℝ}

include ne cone in
theorem two_sided (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x, c*N x ≤ N' x ∧ N' x ≤ C*N x) :
    (∀ j ≥ 1, (c/C)*W_norm N B j ≤ W_norm N' B j ∧ W_norm N' B j ≤ (C/c)*W_norm N B j) ∧
    (c/C)*W_inf_norm N B ≤ W_inf_norm N' B ∧ W_inf_norm N' B ≤ (C/c)*W_inf_norm N B := by
  obtain ⟨hi,hinf⟩ := comparable_norms_error_le B ne cone N N' hc hC h
  have rev (x : X) : C⁻¹ * N' x ≤ N x ∧ N x ≤ c⁻¹ * N' x :=
    ⟨(inv_mul_le_iff₀ hC).mpr (h x).2,(le_inv_mul_iff₀ hc).mpr (h x).1⟩
  obtain ⟨lo,linf⟩ := comparable_norms_error_le B ne cone N' N
    (inv_pos.mpr hC) (inv_pos.mpr hc) rev
  have flip (x y : ℝ) (le : x ≤ c⁻¹ / C⁻¹ * y) : (c/C)*x ≤ y := by
    have bound := mul_le_mul_of_nonneg_left le (div_pos hc hC).le
    exact bound.trans_eq (by field_simp)
  exact ⟨fun j hj => ⟨flip _ _ (lo j hj),hi j hj⟩,flip _ _ linf,hinf⟩

include ne cone in
theorem stable_strict {j : ℕ} (hj : 1 ≤ j) (gap : W_inf_norm N B < W_norm N B j) :
    ∀ᶠ r in 𝓝 (1:ℝ), ∀ (N' : RealNorm X) (c C : ℝ), 0 < c → 0 < C → C/c = r →
      (∀ x, c*N x ≤ N' x ∧ N' x ≤ C*N x) → W_inf_norm N' B < W_norm N' B j := by
  have hc : Continuous (fun r : ℝ => r*(r*W_inf_norm N B)) :=
    continuous_id.mul (continuous_id.mul continuous_const)
  have h0 : (1:ℝ)*(1*W_inf_norm N B) < W_norm N B j := by simpa using gap
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with r hr N' c C cp Cp eq h
  subst r
  obtain ⟨_,hinf⟩ := comparable_norms_error_le B ne cone N N' cp Cp h
  have rev (x : X) : C⁻¹ * N' x ≤ N x ∧ N x ≤ c⁻¹ * N' x :=
    ⟨(inv_mul_le_iff₀ Cp).mpr (h x).2,(le_inv_mul_iff₀ cp).mpr (h x).1⟩
  have lo := (comparable_norms_error_le B ne cone N' N (inv_pos.mpr Cp)
    (inv_pos.mpr cp) rev).1 j hj
  rw [show c⁻¹/C⁻¹ = C/c by field_simp] at lo
  exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_left hinf
    (div_pos Cp cp).le).trans_lt ((show C/c*(C/c*W_inf_norm N B) < W_norm N B j from hr).trans_le lo))
    (div_pos Cp cp).le

end FiniteMenus

end
end StructureCompetition.Intrinsic
