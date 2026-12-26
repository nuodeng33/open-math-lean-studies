module

public import RankCompetition.NR01.ShadowSideCost

/-!
# Counting the polygons and their lengths
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}


variable {S T : Finset I} {p q : ℕ}

def faces (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (p : ℕ) :=
  (univ.powersetCard p).filter fun S => (onFace W b S).Nonempty

theorem mem_faces : S ∈ faces W b p ↔ S.card = p ∧ (onFace W b S).Nonempty := by
  simp only [faces,mem_filter,mem_powersetCard,subset_univ,true_and]

include F in
theorem all_pairs : (faces W b 2).card = 45 := by
  have he : faces W b 2 = (univ : Finset I).powersetCard 2 := by
    apply Subset.antisymm (filter_subset _ _)
    intro S hs
    have h := (mem_powersetCard.mp hs).2
    obtain ⟨v,hv⟩ := F.full.cover S h.le
    exact mem_faces.mpr ⟨h,v,mem_onFace.mpr hv⟩
  rw [he,card_powersetCard,card_univ,F.labels]
  decide

theorem lower_faces (p : ℕ) (hx : S ⊆ active x.val) :
    (faces W b p).filter (fun T => T ⊆ S) = S.powersetCard p := by
  ext T
  rw [mem_filter,mem_faces,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,x,mem_onFace.mpr (h.1.trans hx)⟩,h.1⟩⟩

include F in
theorem lengths (p : ℕ) :
    ∑ S ∈ faces W b p, (onFace W b S).card = 42 * Nat.choose 5 p := by
  have hv (x : Points W b) (_ : x ∈ (univ : Finset (Points W b))) :
      ∑ S ∈ faces W b p, (if S ⊆ active x.val then 1 else 0 : ℕ) = Nat.choose 5 p := by
    rw [← card_filter,lower_faces p (Subset.rfl : active x.val ⊆ active x.val),
      card_powersetCard,F.full.card]
  simp only [onFace,card_filter]
  rw [sum_comm,sum_congr rfl hv,sum_const,card_univ,F.full.size,smul_eq_mul]

theorem upper_faces (hs : S.card = 2) :
    ((faces W b 3).filter (fun T => S ⊆ T)).card = (used W b S).card := by
  have he : (faces W b 3).filter (fun T => S ⊆ T) =
      (used W b S).image (fun r => insert r S) := by
    ext T
    rw [mem_filter,mem_faces,mem_image]
    constructor
    · rintro ⟨⟨ht,z,hz⟩,hst⟩
      obtain ⟨r,hr⟩ := card_eq_one.mp (show (T \ S).card = 1 by
        rw [card_sdiff_of_subset hst,ht,hs])
      obtain ⟨hrT,hn⟩ := mem_sdiff.mp (show r ∈ T \ S by rw [hr]; simp)
      have hz' := mem_onFace.mp hz
      exact ⟨r,mem_used.mpr ⟨hn,z,hz' hrT,hst.trans hz'⟩,
        eq_of_subset_of_card_le (insert_subset hrT hst) (by
          rw [ht,card_insert_of_notMem hn,hs])⟩
    rintro ⟨r,hr,rfl⟩
    obtain ⟨hn,z,hz,hsz⟩ := mem_used.mp hr
    exact ⟨⟨by rw [card_insert_of_notMem hn,hs],z,mem_onFace.mpr (insert_subset hz hsz)⟩,
      subset_insert _ _⟩
  rw [he]
  apply card_image_of_injOn
  intro i hi j _ he'
  change insert i S = insert j S at he'
  have h : i ∈ insert j S := by rw [← he']; exact mem_insert_self _ _
  exact (mem_insert.mp h).resolve_right (mem_used.mp hi).1

include F in
theorem polygon_count : (faces W b 3).card = 100 := by
  have hv (S : Finset I) (h : S ∈ faces W b 2) :
      (onFace W b S).card + 4 = 2 * ∑ T ∈ faces W b 3, (if S ⊆ T then 1 else 0 : ℕ) := by
    have hs := (mem_faces.mp h).1
    rw [← card_filter,upper_faces hs,F.two_count hs]
  have hw (T : Finset I) (h : T ∈ faces W b 3) :
      ∑ S ∈ faces W b 2, (if S ⊆ T then 1 else 0 : ℕ) = 3 := by
    obtain ⟨ht,z,hz⟩ := mem_faces.mp h
    rw [← card_filter,lower_faces 2 (mem_onFace.mp hz),card_powersetCard,ht]
    decide
  have he := sum_congr rfl hv
  rw [sum_add_distrib,F.lengths,sum_const,smul_eq_mul,F.all_pairs,← mul_sum,
    sum_comm,sum_congr rfl hw,sum_const,smul_eq_mul] at he
  have hc : Nat.choose 5 2 = 10 := by decide
  rw [hc] at he
  omega

def shapes (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (p : ℕ) :=
  (faces W b 3).filter fun S => (onFace W b S).card = p

theorem mem_shapes : S ∈ shapes W b p ↔
    S ∈ faces W b 3 ∧ (onFace W b S).card = p := mem_filter

include F in
theorem lengths_identity (h : Short W b) :
    (shapes W b 5).card = 20 + (shapes W b 3).card := by
  have hv (S : Finset I) (hs : S ∈ faces W b 3) :
      (onFace W b S).card + (if (onFace W b S).card = 3 then 1 else 0) =
      4 + (if (onFace W b S).card = 5 then 1 else 0) := by
    obtain ⟨hc,z,hz⟩ := mem_faces.mp hs
    have := (F.three_bound hc (mem_onFace.mp hz)).1
    have := h hc
    split_ifs <;> omega
  have he := sum_congr rfl hv
  rw [sum_add_distrib,F.lengths,sum_add_distrib,sum_const,smul_eq_mul,F.polygon_count,
    ← card_filter,← card_filter,show Nat.choose 5 3 = 10 by decide] at he
  unfold shapes
  omega


end FiveSlice

end RankCompetition.NR01.Odd.Slice
