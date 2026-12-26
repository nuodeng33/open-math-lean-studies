module

public import RankCompetition.NR01.TransferNineFrame
public import RankCompetition.NR01.TransferNineCircle

/-! Transport the transverse directions with a fixed positive
normalization, first along edges of the simplex and then
to their projections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : NineSlice W b)
  {i j k l : I}

theorem nine_same_slack (hn : P.Normalized) (hi : i ∈ P.L) (hk : k ∈ P.T) :
    (F.next (P.v i) k).val i = (P.v i).val i := by
  obtain ⟨u,hu⟩ := hn
  have hdiag (z : Points W b) (hz : ∀ j ∈ P.L, j ≠ i → z.val j = 0) :
      u i * z.val i = 1 := by
    rw [← hu z,sum_eq_single_of_mem i hi]
    exact fun _ h hne => mul_eq_zero_of_right _ (hz _ h hne)
  have hv := hdiag (P.v i) fun _ h ne => P.v_zero hi (P.subset h) ne
  have hw := hdiag (F.next (P.v i) k) (by
    intro j hj hne
    have hjk : j ≠ k := fun e => (mem_sdiff.mp hk).2 (e ▸ hj)
    exact mem_active.mp (F.keeps (P.trans_active hi hk)
      (mem_active.mpr (P.v_zero hi (P.subset hj) hne)) hjk))
  exact mul_left_cancel₀ (mul_ne_zero_iff.mp (hv.trans_ne one_ne_zero)).1 (hw.trans hv.symm)

theorem nine_outside (hn : P.Normalized) (hi : i ∈ P.L) (hk : k ∈ P.T) :
    F.add (P.v i) k ∉ P.U := by
  have hv := P.trans_active hi hk
  intro h
  have eq : F.add (P.v i) k = i := by
    by_contra ne
    exact F.enters hv (by rw [P.act _ hi]; exact mem_erase.mpr ⟨ne,h⟩)
  have he := (F.star (P.v i)).adds k hv
  change F.add (P.v i) k ∈ active (F.next (P.v i) k).val at he
  rw [eq,mem_active,P.nine_same_slack F hn hi hk] at he
  exact (P.v_pos hi).ne' he

theorem nine_change_set (hi : i ∈ P.L) (hk : k ∈ P.T) :
    active (F.next (P.v i) k).val =
      insert (F.add (P.v i) k) ((P.U.erase i).erase k) := by
  rw [F.exchange (P.trans_active hi hk),P.act _ hi]

theorem nine_constant (hn : P.Normalized) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hl : l ∈ P.U) (hne : l ≠ k) :
    (F.next (P.v i) k).val l = (P.v i).val l := by
  by_cases h : l = i
  · subst l
    exact P.nine_same_slack F hn hi hk
  have hv := P.v_zero hi hl h
  exact (mem_active.mp (F.keeps (P.trans_active hi hk) (mem_active.mpr hv) hne)).trans hv.symm

theorem nine_parallel (hn : P.Normalized) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) :
    ∃ t : ℝ, 0 < t ∧
      M.proj (F.next (P.v j) k).val - M.proj (P.v j).val =
        t • (M.proj (F.next (P.v i) k).val - M.proj (P.v i).val) := by
  let v := F.next (P.v i) k
  let w := F.next (P.v j) k
  have hv : 0 < v.val k := pos_of_off (F.omits (P.trans_active hi hk))
  have hw : 0 < w.val k := pos_of_off (F.omits (P.trans_active hj hk))
  let t := w.val k / v.val k
  have he : w.val - (P.v j).val = t • (v.val - (P.v i).val) := by
    apply sub_eq_zero.mp
    refine (P.v i).property.2 _ (W.sub_mem
      (diff_mem w.property.1.1 (P.v j).property.1.1)
      (W.smul_mem _ (diff_mem v.property.1.1 (P.v i).property.1.1))) ?_
    intro l hl
    by_cases h : l = k
    · subst l
      simp [P.v_T hi hk,P.v_T hj hk,t,hv.ne']
    rw [P.act _ hi] at hl
    have hlu := (mem_erase.mp hl).2
    simp [v,w,P.nine_constant F hn hi hk hlu h,P.nine_constant F hn hj hk hlu h]
  refine ⟨t,div_pos hw hv,?_⟩
  simpa only [map_sub,map_smul] using congrArg M.proj he

end Packet

end RankCompetition.NR01.Odd.Slice
