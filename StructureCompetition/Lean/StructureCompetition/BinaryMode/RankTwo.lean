module

public import StructureCompetition.BinaryMode.Stability

/-! In format 2 by 2 by 3, every normalized global minimizer omits an output direction. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace

theorem global_rank_two {U : Tensor 3 2} (hs : spectral U=1) (hu : GlobalMinimum U) :
    finrank ℝ (LinearMap.range U.toLinearMap) ≤ 2 := by
  have h := (ordinary_classification (by decide) (by decide) (by decide) hs).mp hu
  let D : Tensor 1 2 := 0
  have hw : Whole U D := by
    intro x y
    rw [h x y,mul_pow]
    simp [D]
  obtain ⟨P⟩ := select_planes (cross_alt hw) (cross_contraction hw) (show 2*1≤2 by decide)
  have hc : P.cost≤0 := (P.ordinary_cost hw (by omega)).trans_eq
    (by rw [(energy_zero_iff D).mpr rfl,mul_zero])
  have he := (P.low_sum hw).trans hc
  have hl : ∀ i, U (P.low i)=0 := by
    have hn (i) (_ : i∈Finset.univ) : 0≤‖U (P.low i)‖^2 := sq_nonneg _
    have e := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
      (le_antisymm he (Finset.sum_nonneg hn))
    intro i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (e i (Finset.mem_univ _)))
  apply kernel_rank U P.frames.2.1 hl
  rw [twins_card,finrank_domain]

theorem missing_row {U : Tensor 3 2} (hr : finrank ℝ (LinearMap.range U.toLinearMap) ≤ 2) :
    ∃ w : Vec 3, ‖w‖=1 ∧ ∀ z, ⟪w,U z⟫=0 := by
  let S := LinearMap.range U.toLinearMap
  have hn : Sᗮ≠⊥ := by
    intro h
    have e := S.finrank_add_finrank_orthogonal
    rw [h,finrank_bot,add_zero,finrank_vec] at e
    exact (by decide : ¬3≤2) (e ▸ hr)
  obtain ⟨v,hv,hne⟩ := Sᗮ.ne_bot_iff.mp hn
  refine ⟨_,normalized hne,fun z => ?_⟩
  have h := (Submodule.mem_orthogonal S v).mp hv (U z) ⟨z,rfl⟩
  rw [real_inner_smul_left,real_inner_comm,h,mul_zero]

theorem missing_row_bound {U : Tensor 3 2} (A : Tensor 3 2) {w : Vec 3}
    (hw : ‖w‖=1) (h : ∀ z, ⟪w,U z⟫=0) :
    ‖row A w‖^2≤energy (A-U) := by
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 3) 0 hw
  have he : row (A-U) (b 0)=row A w := by
    apply ext_inner_right ℝ
    intro z
    rw [hb,row_inner,row_inner]
    change ⟪w,A z-U z⟫=_
    rw [inner_sub_right,h,sub_zero]
  rw [energy_rows _ b,←he]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (‖row (A-U) (b i)‖)) (Finset.mem_univ (0:Fin 3))

end
end StructureCompetition.BinaryMode
