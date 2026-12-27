module

public import RankCompetition.NR01.GaleTenCell

/-!
# A common homogeneous coordinate for the transverse edges
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

theorem corner_pos (h : C.Ready P) (hi : i ∈ P.L) :
    0 < C.old (P.v i) i := by
  refine (C.old_nn _ _).lt_of_ne fun he => ?_
  have ha := mem_active.mpr he.symm
  rw [(h i hi).2.1,P.act i hi] at ha
  exact (packet_erase.mp ha).1 rfl

theorem corner_zero (hi : i ∈ P.L) (hj : j ∈ P.U) (hne : j ≠ i) :
    C.old (P.v i) j = 0 :=
  C.old_zero (mem_active.mpr (P.v_zero hi hj hne))

theorem determines (h : C.Ready P) (hz : z ∈ C.p.space)
    (hu : ∀ i ∈ P.U, z i = 0) : z = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
  have he : z = C.p.mass z • C.old (P.v i) := by
    apply sub_eq_zero.mp
    refine (P.v i).property.2 _ ((C.p.dir_iff _).mpr
      ⟨C.p.space.sub_mem hz (C.p.space.smul_mem _ (C.old_mem _)),?_⟩) ?_
    · rw [map_sub,map_smul,C.old_mass,smul_eq_mul,mul_one,sub_self]
    intro j hj
    have hj' := C.old_zero hj
    rw [P.act _ hi] at hj
    simp [hu j (packet_erase.mp hj).2,hj']
  have hm : C.p.mass z * C.old (P.v i) i = 0 :=
    (congrFun he i).symm.trans (hu _ (P.subset hi))
  simpa only [(mul_eq_zero.mp hm).resolve_right (C.corner_pos h hi).ne',zero_smul] using he

structure Axis (C : Scene n) (P : C.Cell) (k : Label) (w : Ambient) : Prop where
  mem : w ∈ C.p.space
  here : w k = 1
  zeros : ∀ j ∈ P.U, j ≠ k → w j = 0

theorem axis (h : C.Ready P) (hk : k ∈ P.T) :
    ∃ w, C.Axis P k w := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
  obtain ⟨u,hu⟩ := (C.basis (P.v i)).2 (fun a => if a.val = k then 1 else 0)
  have ucoord (a : Label) (ha : a ∈ active (P.v i).val) :
      u.val a = if a = k then 1 else 0 := congrFun hu ⟨a,ha⟩
  let s := u.val i / C.old (P.v i) i
  refine ⟨u.val - s • C.old (P.v i),
    C.p.space.sub_mem ((C.p.dir_iff _).mp u.property).1 (C.p.space.smul_mem _ (C.old_mem _)),?_,?_⟩
  · rw [Pi.sub_apply,Pi.smul_apply,C.old_zero (C.initial hi hk),smul_zero,sub_zero,
      ucoord k (C.initial hi hk),ite_eq_left rfl]
  intro j hj hjk
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : j = i
  · subst j
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (C.corner_pos h hi).ne').symm
  have hm : j ∈ active (P.v i).val := mem_active.mpr (P.v_zero hi hj he)
  rw [ucoord j hm,ite_eq_right hjk,C.old_zero hm,mul_zero,sub_zero]

theorem axis_expand (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hz : C.Ray (P.v i) k a z) :
    z = (z i / C.old (P.v i) i) • C.old (P.v i) + z k • w := by
  apply sub_eq_zero.mp
  refine C.determines h (C.p.space.sub_mem hz.mem (C.p.space.add_mem
    (C.p.space.smul_mem _ (C.old_mem _)) (C.p.space.smul_mem _ hw.mem))) ?_
  intro j hj
  rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases he : j = k
  · subst j
    rw [C.old_zero (C.initial hi hk),hw.here,mul_zero,zero_add,mul_one,sub_self]
  rw [hw.zeros _ hj he,mul_zero,add_zero]
  by_cases he' : j = i
  · subst j
    rw [div_mul_cancel₀ _ (C.corner_pos h hi).ne',sub_self]
  rw [hz.keep _ (mem_active.mpr (P.v_zero hi hj he')) he,C.corner_zero hi hj he',mul_zero,
    sub_zero]

end Scene

end RankCompetition.NR01.Odd.Ten
