module

public import RankCompetition.NR01.ShadowCircle
public import RankCompetition.NR01.ShadowDirection

/-!
# Common transverse coordinates without a parity assumption
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

def factor (i k : I) : ℝ := (F.next (P.v i) k).val i / (P.v i).val i

theorem next_pos (hi : i ∈ P.L) (hk : k ∈ P.T) :
    0 < (F.next (P.v i) k).val i := by
  apply pos_of_off
  intro h
  apply P.full k hk (F.next (P.v i) k)
  intro j hj
  obtain ⟨hne,hju⟩ := mem_erase.mp hj
  by_cases he : j = i
  · exact he.symm ▸ h
  exact F.keeps (P.trans_active hi hk) (mem_active.mpr (P.v_zero hi hju he)) hne

theorem factor_pos (hi : i ∈ P.L) (hk : k ∈ P.T) :
    0 < P.factor F i k := div_pos (P.next_pos F hi hk) (P.v_pos hi)

theorem untouched (hi : i ∈ P.L) (hk : k ∈ P.T) :
    F.add (P.v i) k ∉ P.U := by
  intro ha
  have he : F.add (P.v i) k = i := by
    by_contra ne
    apply F.enters (P.trans_active hi hk)
    rw [P.act _ hi]
    exact mem_erase.mpr ⟨ne,ha⟩
  have hnew : F.add (P.v i) k ∈ active (F.next (P.v i) k).val :=
    (F.star _).adds _ (P.trans_active hi hk)
  rw [he] at hnew
  exact (P.next_pos F hi hk).ne' (mem_active.mp hnew)

def offset (i k : I) : I → ℝ :=
  (F.next (P.v i) k).val - P.factor F i k • (P.v i).val

theorem offset_mem (i k : I) : P.offset F i k ∈ M.space :=
  M.space.sub_mem (M.mem _) (M.space.smul_mem _ (M.mem _))

theorem offset_mass (i k : I) : M.mass (P.offset F i k) = 1 - P.factor F i k := by
  rw [offset,map_sub,map_smul,smul_eq_mul,M.norm,M.norm,mul_one]

theorem offset_self (hi : i ∈ P.L) (hk : k ∈ P.T) :
    P.offset F i k k = (F.next (P.v i) k).val k := by
  simp [offset,P.v_T hi hk]

theorem offset_pos (hi : i ∈ P.L) (hk : k ∈ P.T) :
    0 < P.offset F i k k := by
  rw [P.offset_self F hi hk]
  exact pos_of_off (F.omits (P.trans_active hi hk))

theorem offset_zero (hi : i ∈ P.L) (hk : k ∈ P.T) (hl : l ∈ P.U) (hne : l ≠ k) :
    P.offset F i k l = 0 := by
  by_cases e : l = i
  · subst l
    simp [offset,factor,(P.v_pos hi).ne']
  have hlv := P.v_zero hi hl e
  have hlw := mem_active.mp (F.keeps (P.trans_active hi hk) (mem_active.mpr hlv) hne)
  simp [offset,hlv,hlw]

include M in
theorem proportional (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) :
    ∃ t : ℝ, 0 < t ∧ P.offset F j k = t • P.offset F i k ∧
      (1 - P.factor F j k) = t * (1 - P.factor F i k) := by
  let t := P.offset F j k k / P.offset F i k k
  have ht : 0 < t := div_pos (P.offset_pos F hj hk) (P.offset_pos F hi hk)
  have he : P.offset F j k = t • P.offset F i k := by
    apply sub_eq_zero.mp
    refine P.determined M (M.space.sub_mem (P.offset_mem M F _ _)
      (M.space.smul_mem _ (P.offset_mem M F _ _))) ?_
    intro l hl
    by_cases e : l = k
    · subst l
      simp [t,(P.offset_pos F hi hk).ne']
    simp [P.offset_zero F hi hk hl e,P.offset_zero F hj hk hl e]
  refine ⟨t,ht,he,?_⟩
  rw [← P.offset_mass M F,← P.offset_mass M F,he,map_smul,smul_eq_mul]

include M in
theorem interpolate (hi : i ∈ P.L) (z : Points W b) :
    (1 : ℝ) = (∑ j ∈ P.L, z.val j / (P.v j).val j) +
      ∑ k ∈ P.T, (z.val k / P.offset F i k k) * (1 - P.factor F i k) := by
  let v (l : I) := (z.val l / (P.v l).val l) • (P.v l).val
  let w (l : I) := (z.val l / P.offset F i l l) • P.offset F i l
  have hv (l : I) : v l ∈ M.space := M.space.smul_mem _ (M.mem _)
  have hw (l : I) : w l ∈ M.space := M.space.smul_mem _ (P.offset_mem M F _ _)
  have h : z.val = (∑ l ∈ P.L, v l) + ∑ l ∈ P.T, w l := by
    apply sub_eq_zero.mp
    refine P.determined M (M.space.sub_mem (M.mem z) (M.space.add_mem
      (M.space.sum_mem fun l _ => hv l) (M.space.sum_mem fun l _ => hw l))) ?_
    intro l hl
    rw [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
    by_cases hm : l ∈ P.L
    · have hn : l ∉ P.T := fun e => (mem_sdiff.mp e).2 hm
      have he : ∀ a ∈ P.T, w a l = 0 := by
        intro a ha
        simp [w,P.offset_zero F hi ha hl (fun e => hn (e.symm ▸ ha))]
      rw [sum_eq_zero he,sum_eq_single_of_mem l hm]
      · simp [v,(P.v_pos hm).ne']
      intro a ha ne
      simp [v,P.v_zero ha hl ne.symm]
    have ht : l ∈ P.T := mem_sdiff.mpr ⟨hl,hm⟩
    have he : ∀ a ∈ P.L, v a l = 0 := fun a ha => by simp [v,P.v_T ha ht]
    rw [sum_eq_zero he,sum_eq_single_of_mem l ht]
    · simp [w,(P.offset_pos F hi ht).ne']
    intro a ha ne
    simp [w,P.offset_zero F hi ha hl ne.symm]
  have e := congrArg M.mass h
  simpa only [v,w,M.norm,map_add,map_sum,map_smul,smul_eq_mul,mul_one,P.offset_mass M F] using e

include M in
theorem avoids_omission (hi : i ∈ P.L) (hf : ∀ k ∈ P.T, 1 ≤ P.factor F i k)
    (z : Points W b) : ¬P.L ⊆ active z.val := by
  intro h
  have he : ∑ l ∈ P.L, z.val l / (P.v l).val l = 0 :=
    sum_eq_zero fun _ hl => by rw [mem_active.mp (h hl),zero_div]
  have hu := P.interpolate M F hi z
  rw [he,zero_add] at hu
  apply (zero_lt_one : (0:ℝ) < 1).not_ge
  rw [hu]
  exact sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (z.property.1.2 k) (P.offset_pos F hi hk).le) (sub_nonpos.mpr (hf k hk))

end Packet

end RankCompetition.NR01.Odd.Slice
