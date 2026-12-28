import AffinePrefixTransform
import StructureCompetition.PrefixFamilies.Extension
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Submodule
open scoped Polynomial
noncomputable section
def linearAffine (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p.comp (C a * X+C b)
  map_add' p q := add_comp
  map_smul' c p := by simp [smul_eq_C_mul,mul_comp,C_comp]
@[simp] theorem linearAffine_mul (a b : ℝ) (p q : ℝ[X]) :
    linearAffine a b (p*q)=linearAffine a b p*linearAffine a b q := mul_comp p q _
theorem linearAffine_deg (a b : ℝ) (ha : a≠0) (p : ℝ[X]) :
    (linearAffine a b p).natDegree = p.natDegree := by
  change (p.comp (C a*X+C b)).natDegree = _
  rw [natDegree_comp,natDegree_add_C,natDegree_C_mul ha,natDegree_X,mul_one]
theorem linearAffine_inverse (a b : ℝ) (ha : a≠0) (p : ℝ[X]) :
    linearAffine a b (linearAffine a⁻¹ (-b/a) p) = p := by
  change (p.comp (C a⁻¹*X+C (-b/a))).comp (C a*X+C b) = p
  rw [comp_assoc]
  have e : (C a⁻¹*X+C (-b/a)).comp (C a*X+C b) = X := by
    simp only [add_comp,mul_comp,C_comp,X_comp,mul_add,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    have e : a⁻¹*b + -b/a=0 := by field_simp;ring
    rw [add_assoc,←map_add,e,map_zero,add_zero]
  rw [e,comp_X]
theorem affine_space_map (θ : Parameters) (a q : ℝ) (ha : a≠0) :
    (space (transformed θ a q)).map (linearAffine a (q+a*θ.u/4)) = space θ := by
  ext p
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨d,h⟩ := (mem_space _).mp hf
    apply (mem_space _).mpr
    refine ⟨(linearAffine_deg _ _ ha _).trans_le d,?_⟩
    change missing θ (f.comp _) = 0
    rw [affine_missing θ f d a q,h,mul_zero]
  · intro hp
    obtain ⟨d,h⟩ := (mem_space _).mp hp
    let b := q+a*θ.u/4
    let f := linearAffine a⁻¹ (-b/a) p
    have e : linearAffine a b f = p := linearAffine_inverse a b ha p
    have df : f.natDegree≤6 := (linearAffine_deg _ _ (inv_ne_zero ha) _).trans_le d
    refine ⟨f,(mem_space _).mpr ⟨df,?_⟩,e⟩
    have hm := affine_missing θ f df a q
    change missing θ (linearAffine a b f) = _ at hm
    rw [e,h] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ ha)
theorem map_program_affine {V U : Reg} {j : ℕ} (p : Program U j V) (a b : ℝ) :
    Program (U.map (linearAffine a b)) j (V.map (linearAffine a b)) := by
  induction p with
  | start => exact Program.start
  | @gate n W f g _ hf hg ih =>
    rw [augment,Submodule.map_sup,Submodule.map_span,Set.image_singleton,linearAffine_mul]
    exact ih.gate (Submodule.mem_map.mpr ⟨f,hf,rfl⟩) (Submodule.mem_map.mpr ⟨g,hg,rfl⟩)
theorem runs_transformed_forward {θ : Parameters} {j : ℕ} {Y : ℝ[X]}
    {a q : ℝ} (ha : a≠0) (h : runs (transformed θ a q) j Y) :
    runs θ j (linearAffine a (q+a*θ.u/4) Y) := by
  obtain ⟨V,p,hY⟩ := h
  have hp := map_program_affine p a (q+a*θ.u/4)
  rw [affine_space_map θ a q ha] at hp
  exact ⟨_,hp,Submodule.mem_map.mpr ⟨Y,hY,rfl⟩⟩
#print axioms runs_transformed_forward
end
end StructureCompetition.PrefixFamilies
