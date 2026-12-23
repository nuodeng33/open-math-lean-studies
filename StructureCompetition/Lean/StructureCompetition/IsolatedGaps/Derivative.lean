module

public import StructureCompetition.IsolatedGaps.Along

/-! A real inverse-function argument at the four explicit points. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Filter Topology Set
open scoped Polynomial
noncomputable section

variable {l m : Level} {σ : Side} {v : ParamSpace l}

lemma make_injective {n : ℕ} : Function.Injective (make (n := n)) := by
  intro x y he
  funext i
  exact (make_get x i).symm.trans (he.symm ▸ make_get y i)

theorem kernel_trivial (hm : m.height = l.height+3)
    (h : fderiv ℝ (targetMap l m σ) (basePoint l σ) v = 0) :
    v = 0 := by
  have hl : l ≠ .eight := by intro he;subst l;cases m <;> contradiction
  have hk := kernel_direction hm h
  have hd : (make v.1.2).natDegree ≤ l.degree := (make_height _).trans (by omega)
  obtain ⟨hu,hv⟩ := modulo_independent hl σ (v := v.2) hd hk
  have hh : v.1.2 = 0 := make_injective (hv.trans (by simp [make]))
  exact Prod.ext (Prod.ext (high_vanishes hm h) hh) hu

theorem derivative_injective (hm : m.height = l.height+3) (σ : Side) :
    Function.Injective (fderiv ℝ (targetMap l m σ) (basePoint l σ)) := by
  apply (show Function.Injective
      (fderiv ℝ (targetMap l m σ) (basePoint l σ)).toLinearMap from ?_)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact fun _ h => kernel_trivial hm h

lemma space_size (l : Level) : finrank ℝ (Space l) = l.degree-2 := by
  change finrank ℝ (ℝ × (Fin (l.degree-3) → ℝ)) = _
  rw [Module.finrank_prod,
    Module.finrank_self,Module.finrank_pi,Fintype.card_fin]
  have := l.degree_pos
  omega

lemma size_agreement (hm : m.height = l.height+3) :
    finrank ℝ (ParamSpace l) = finrank ℝ (Space m) := by
  have hh : m.degree = l.degree+12 := by rw [Level.degree,hm,Level.degree];omega
  change finrank ℝ (Space l × (Fin 12 → ℝ)) = _
  rw [Module.finrank_prod,space_size,space_size,Module.finrank_pi,Fintype.card_fin]
  have := l.degree_pos
  omega

theorem derivative_onto (hm : m.height = l.height+3) (σ : Side) :
    Function.Surjective (fderiv ℝ (targetMap l m σ) (basePoint l σ)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (targetMap l m σ) (basePoint l σ)).toLinearMap)
    (size_agreement hm)).mp (derivative_injective hm σ)

theorem open_promotion_map (hm : m.height = l.height+3) (σ : Side) :
    Filter.map (targetMap l m σ) (𝓝 (basePoint l σ)) =
      𝓝 (targetMap l m σ (basePoint l σ)) := by
  have hh := target_smooth l m σ
  have hs := (hh.contDiffAt (x := basePoint l σ)).hasStrictFDerivAt
    (hh.differentiable one_ne_zero _).hasFDerivAt one_ne_zero
  exact hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (derivative_onto hm σ))

end

end StructureCompetition.IsolatedGaps
