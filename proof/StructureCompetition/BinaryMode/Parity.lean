module

public import StructureCompetition.BinaryMode.PartialComplex

/-! The perpendicular complement of a missing axis carries an orthogonal complex structure. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace
variable {n : ℕ} {v : Vec n} {J : Vec n →ₗ[ℝ] Vec n}

theorem complement_complex (h : PartialComplex J v) :
    ∃ Q : (ℝ ∙ v)ᗮ →ₗᵢ[ℝ] (ℝ ∙ v)ᗮ, (∀ y, (Q y : Vec n)=J y) ∧
      ∀ y, ⟪Q y,y⟫=0 := by
  let S := (ℝ ∙ v)ᗮ
  let F : S →ₗ[ℝ] S :=
    (J.comp S.subtype).codRestrict S (fun y => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪v,J y⟫=0
      have he := partial_skew h v y
      rw [h.2.1,inner_zero_left] at he
      exact neg_eq_zero.mp he.symm)
  have hF (y : S) : ‖F y‖=‖y‖ := by
    have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    change ‖J y‖=‖(y:Vec n)‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [h.2.2,ho]
    ring
  exact ⟨⟨F,hF⟩,fun _ => rfl,fun y => h.1 y⟩

theorem partial_odd (hn : 0<n) (hv : ‖v‖=1) (h : PartialComplex J v) : Odd n := by
  cases n with
  | zero => omega
  | succ d =>
    let S := (ℝ ∙ v)ᗮ
    let _ : Fact (finrank ℝ (Vec (d+1)) = d+1) := ⟨finrank_vec _⟩
    have hv' : v≠0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    have hd : finrank ℝ S=d := Submodule.finrank_orthogonal_span_singleton hv'
    let e : Vec d ≃ₗᵢ[ℝ] S := isoOfDim ((finrank_vec d).trans hd.symm)
    obtain ⟨Q,_,hq⟩ := complement_complex h
    let F := e.symm.toLinearIsometry.comp (Q.comp e.toLinearIsometry)
    have hF (y : Vec d) : ⟪y,F y⟫=0 := by
      change ⟪y,e.symm (Q (e y))⟫=0
      rw [←e.inner_map_map,LinearIsometryEquiv.apply_symm_apply,real_inner_comm,hq]
    rcases Nat.even_or_odd d with he|ho
    · exact he.add_one
    have mul : OrthogonalMultiplication (combine LinearMap.id F.toLinearMap) := combine_orthogonal (LinearIsometry.id (R := ℝ) (E := Vec d)) F hF
    obtain ⟨u,w,hu,hw,hz⟩ := zero_product ho (combine LinearMap.id F.toLinearMap)
    have he := mul u w
    rw [hz,norm_zero,hu,hw,mul_one] at he
    exact (zero_ne_one he).elim

end
end StructureCompetition.BinaryMode
