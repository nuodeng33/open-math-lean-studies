module

public import RankCompetition.TR05.JetRolling

/-!
Move several polynomial coefficient lists by the same translation, retaining a fixed background space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {Q I : Type} [Fintype I] (U : Submodule ℝ (Q → ℝ))
  (m : I → ℕ) (F : I → Q → ℝ[X])

def streams (t : ℝ) (z : Σ i, Fin (m i)) := rolling (F z.1) t z.2.val

def motion (t : ℝ) := U.subtype.coprod (Fintype.linearCombination ℝ (streams m F t))

theorem motion_member (t : ℝ) (i : I) {j : ℕ} (hj : j < m i) :
    rolling (F i) t j ∈ (motion U m F t).range := by
  rw [motion,LinearMap.range_coprod,Fintype.range_linearCombination]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i,j,hj⟩,rfl⟩)

variable [Fintype Q]

theorem motion_poly : ∀ v, PMap (fun t => motion U m F t v) := by
  rintro ⟨u,v⟩
  simp only [motion,LinearMap.coprod_apply,Fintype.linearCombination_apply]
  exact (PMap.const _).add (PMap.sum _ (z:=fun i t => v i • streams m F t i)
    (fun i _ => PMap.smul (.const _) (rolling_poly (F i.1) i.2.val)))

theorem flat_motion (x : ℝ)
    (h : ∀ i, rolling (F i) x (m i) ∈ (motion U m F x).range) :
    Flat (motion U m F) x 1 := by
  rintro ⟨u,v⟩
  let W (z : Σ i, Fin (m i)) := ((z.2.val:ℝ)+1) • rolling (F z.1) x (z.2.val+1)
  have hw (z) : W z ∈ (motion U m F x).range := by
    apply Submodule.smul_mem
    rcases (Nat.succ_le_of_lt z.2.isLt).eq_or_lt with e|e
    · rw [show z.2.val+1=m z.1 from e];exact h z.1
    exact motion_member U m F _ _ e
  refine ⟨∑ j, v j • W j, Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (hw j)),?_⟩
  have he : HasDerivAt (fun t => u.val + ∑ j, v j • streams m F t j)
      (∑ j, v j • W j) x :=
    (HasDerivAt.fun_sum (A:=fun j : Σ i, Fin (m i) => fun t => v j • streams m F t j)
      (A':=fun j => v j • W j) (fun j _ =>
        (rolling_deriv (F j.1) x j.2.val).const_smul (v j))).const_add _
  change HasDerivAt (fun t : ℝ => u.val + ∑ j, v j • streams m F (x + t • (1:ℝ)) j) _ _
  have hh := he.scomp_of_eq 0 (straight x 1) (by simp)
  simpa only [Function.comp_def,smul_eq_mul,mul_one,one_smul] using hh

end RankCompetition.TR05.Jet
