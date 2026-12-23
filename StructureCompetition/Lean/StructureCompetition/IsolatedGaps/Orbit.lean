module

public import StructureCompetition.IsolatedGaps.Canonical

/-! Invertible input affine changes and nonzero output scalings act on the same target. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Related (Y Z : ℝ[X]) :=
  ∃ a b c : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ Z = C c * Y.comp (affine a b)

variable {Y Z Q : ℝ[X]} {n : ℕ}

lemma Related.refl (Y : ℝ[X]) : Related Y Y :=
  ⟨1,0,1,one_ne_zero,one_ne_zero,by rw [affine_id,comp_X,C_1,one_mul]⟩

lemma Related.trans (h : Related Y Z) (k : Related Z Q) : Related Y Q := by
  obtain ⟨a,b,c,ha,hc,rfl⟩ := h
  obtain ⟨u,v,w,hu,hw,rfl⟩ := k
  refine ⟨a*u,a*v+b,w*c,mul_ne_zero ha hu,mul_ne_zero hw hc,?_⟩
  rw [C_mul_comp,comp_assoc,compose_affine,map_mul,mul_assoc]

lemma Related.symm (h : Related Y Z) : Related Z Y := by
  obtain ⟨a,b,c,ha,hc,rfl⟩ := h
  refine ⟨a⁻¹,-a⁻¹*b,c⁻¹,inv_ne_zero ha,inv_ne_zero hc,?_⟩
  rw [C_mul_comp,comp_assoc,compose_affine,mul_inv_cancel₀ ha,← mul_assoc a (-a⁻¹) b,
    mul_neg,mul_inv_cancel₀ ha,neg_one_mul,neg_add_cancel,affine_id,comp_X,
    ← mul_assoc,← map_mul,inv_mul_cancel₀ hc,C_1,one_mul]

lemma Related.degree (h : Related Y Z) : Z.natDegree = Y.natDegree := by
  obtain ⟨a,b,c,ha,hc,rfl⟩ := h
  rw [natDegree_C_mul hc,comp_degree Y ha]

lemma related_center (ht : Y.coeff n ≠ 0) : Related Y (centered n Y) := by
  exact ⟨1,offset n Y,_,one_ne_zero,inv_ne_zero ht,
    by rw [centered,taylor_apply,affine,C_1,one_mul]⟩

lemma related_dilate (n : ℕ) {a : ℝ} (ha : a ≠ 0) (Y : ℝ[X]) :
    Related Y (dilate n a Y) :=
  ⟨a,0,_,ha,inv_ne_zero (pow_ne_zero n ha),by rw [dilate,affine,C_0,add_zero]⟩

lemma related_canonical (ht : Y.coeff n ≠ 0) (hb : betaRow n Y ≠ 0) :
    Related Y (canonical n Y) :=
  (related_center ht).trans (related_dilate n (root3_ne hb) _)

lemma related_scale {a : ℝ} (ha : a ≠ 0) (Y : ℝ[X]) : Related Y (C a*Y) :=
  ⟨1,0,a,one_ne_zero,ha,by rw [affine_id,comp_X]⟩

end

end StructureCompetition.IsolatedGaps
