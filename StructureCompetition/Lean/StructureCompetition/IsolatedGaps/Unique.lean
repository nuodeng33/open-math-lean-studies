module

public import StructureCompetition.IsolatedGaps.Orbit

/-! Uniqueness of the normalized nonzero third-drop slice, even for negative dilations. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l : Level} {Y Z : ℝ[X]} {z β g u v w : ℝ}

theorem centered_related (hy : Head l Y z β g) (hz : Head l Z u v w)
    (he : Related Y Z) : ∃ a ≠ (0:ℝ), Z = dilate l.degree a Y := by
  obtain ⟨a,b,c,ha,hc,rfl⟩ := he
  have hd := l.degree_pos
  have hn : 0 < l.degree := by omega
  have ht := hz.top
  rw [coeff_C_mul,top_affine hy.degree.le,hy.top,mul_one] at ht
  have h₁ := hz.center
  rw [coeff_C_mul,next_affine hy.degree.le hn,hy.center,zero_add,hy.top,mul_one] at h₁
  have hh : (l.degree:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : b = 0 := by
    by_contra hb
    exact (mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hh hb))) h₁
  have h₂ : c = (a^l.degree)⁻¹ := eq_inv_of_mul_eq_one_left ht
  exact ⟨a,ha,by rw [dilate,h₂,hb,affine,C_0,add_zero]⟩

theorem canonical_unique (hy : Head l Y z β g) (hb : β = 0 ∨ β = 1)
    (hz : Head l Z u 1 w) (he : Related Y Z) : Z = Y := by
  obtain ⟨a,ha,rfl⟩ := centered_related hy hz he
  have hn := l.degree_pos
  have ht := hz.2.2.1
  rw [dilate_row _ ha _ (by omega),hy.2.2.1,div_eq_iff (pow_ne_zero _ ha),one_mul] at ht
  rcases hb with rfl|rfl
  · exact False.elim (pow_ne_zero 3 ha ht.symm)
  have h : a = 1 := Odd.pow_injective (by decide : Odd 3) (by simpa using ht.symm)
  rw [h,dilate_one]

theorem zero_invariant (hy : Head l Y z 0 g) (hz : Head l Z u v w)
    (he : Related Y Z) : v = 0 := by
  obtain ⟨a,ha,rfl⟩ := centered_related hy hz he
  have hn := l.degree_pos
  rw [← hz.2.2.1,dilate_row _ ha _ (by omega),hy.2.2.1,zero_div]

end

end StructureCompetition.IsolatedGaps
