module

public import RankCompetition.NR01.TransferNineAction
public import RankCompetition.NR01.TransferNineOrder

/-! For a common labeling on two slices the bitwise
intersection test is exact. When it is a single bit,
only the corresponding coordinate contributes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W U : Submodule ℝ Vector} {b c : Vector}

def supportCode (p : Equiv.Perm Label) (v : Points W b) :=
  code ((liveSet v).image p)

lemma support_inj (p : Equiv.Perm Label) :
    Function.Injective (supportCode (W := W) (b := b) p) :=
  code_inj.comp (mask_inj p.symm)

lemma support_lt (p : Equiv.Perm Label) (v : Points W b) : supportCode p v < 512 :=
  code_lt _

lemma support_bit (p : Equiv.Perm Label) (v : Points W b) (i : Label) :
    (supportCode p v).testBit (p i).val = true ↔ v.val i ≠ 0 := by
  rw [supportCode,test_code,← live,mem_image]
  exact ⟨fun ⟨j,hj,e⟩ => p.injective e ▸ hj,fun h => ⟨i,h,rfl⟩⟩

lemma support_move (p q : Equiv.Perm Label) (v : Points W b) :
    rearrange (action (q.symm.trans p)) (supportCode q v) = supportCode p v := by
  rw [supportCode,rearrange_code,supportCode,image_image]
  simp [Function.comp_def]

lemma support_zero (p : Equiv.Perm Label) (v : Points W b) (w : Points U c) :
    supportCode p v &&& supportCode p w = 0 ↔ weight v.val w.val = 0 := by
  rw [supportCode,supportCode,code_disjoint,disjoint_left,weight_apply,
    sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (v.property.1.2 _) (w.property.1.2 _))]
  constructor
  · intro h i _
    by_cases hi : v.val i = 0
    · rw [hi,zero_mul]
    have hh : w.val i = 0 := by
      by_contra hn
      exact h (mem_image_of_mem p (live.mpr hi)) (mem_image_of_mem p (live.mpr hn))
    rw [hh,mul_zero]
  intro h i hv hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨k,hk,he⟩ := mem_image.mp hw
  have he' := p.injective he
  subst k
  exact mul_ne_zero (live.mp hj) (live.mp hk) (h _ (mem_univ _))

lemma support_single (p : Equiv.Perm Label) (v : Points W b) (w : Points U c) (i : Label)
    (h : supportCode p v &&& supportCode p w = 2^(p i).val) :
    weight v.val w.val = v.val i*w.val i := by
  rw [supportCode,supportCode,code_single] at h
  rw [weight_apply]
  refine sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ?_)
  by_contra hn
  obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp hn
  have ht : p j ∈ (liveSet v).image p ∩ (liveSet w).image p :=
    mem_inter.mpr ⟨mem_image_of_mem _ (live.mpr hv),mem_image_of_mem _ (live.mpr hw)⟩
  rw [h,mem_singleton] at ht
  exact hj (p.injective ht)

end RankCompetition.NR01.Odd.Nine
