module

public import RankCompetition.NR01.ShadowSpread

/-!
# Coordinates and sizes of faces with two, three and four active constraints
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

variable {S T : Finset I}

def used (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (S : Finset I) :=
  Sᶜ.filter fun k => ∃ v : Points W b, insert k S ⊆ active v.val

@[simp] theorem mem_used : i ∈ used W b S ↔
    i ∉ S ∧ ∃ v : Points W b, i ∈ active v.val ∧ S ⊆ active v.val := by
  simp only [used,mem_filter,mem_compl,insert_subset_iff]

theorem used_le (S : Finset I) : (used W b S).card ≤ Fintype.card I - S.card := by
  rw [← card_compl]
  exact card_le_card (filter_subset _ _)

include F in
theorem two_count (hs : S.card = 2) :
    (onFace W b S).card + 4 = 2 * (used W b S).card := by
  have h1 : incidentSets W b S 1 = (used W b S).image (fun a => {a}) := by
    ext T
    simp only [incidentSets,mem_filter,mem_powersetCard,mem_image,mem_used]
    constructor
    · rintro ⟨⟨hT,hc⟩,v,hv⟩
      obtain ⟨k,rfl⟩ := card_eq_one.mp hc
      exact ⟨k,⟨mem_compl.mp (hT (mem_singleton_self _)),v,
        hv (mem_union_right _ (mem_singleton_self _)), fun _ h => hv (mem_union_left _ h)⟩,rfl⟩
    rintro ⟨k,⟨hk,v,hv,hS⟩,rfl⟩
    exact ⟨⟨singleton_subset_iff.mpr (mem_compl.mpr hk),card_singleton _⟩,v,
      union_subset hS (singleton_subset_iff.mpr hv)⟩
  have h1' : (incidentSets W b S 1).card = (used W b S).card := by
    rw [h1,card_image_of_injective]
    exact fun _ _ he => singleton_inj.mp he
  obtain ⟨D,hd⟩ := directions_of_basis F.full.simple
  obtain ⟨f,hf⟩ := hd.objective
  have h0 : (incidentSets W b S 0).card = 1 := by
    obtain ⟨v,hv⟩ := F.full.cover S hs.le
    have h : incidentSets W b S 0 = {∅} := by
      ext T
      simp only [incidentSets,mem_filter,mem_powersetCard,card_eq_zero,mem_singleton]
      constructor
      · exact fun e => e.1.2
      rintro rfl
      exact ⟨⟨empty_subset _,rfl⟩,v,by rw [union_empty]; exact hv⟩
    rw [h,card_singleton]
  let a (v : Points W b) := (incoming D f v \ S).card
  let c (v : Points W b) := (incoming D (-f) v \ S).card
  have hsum (v : Points W b) (hv : v ∈ onFace W b S) : a v + c v = 3 := by
    have hc : (active v.val \ S).card = 3 := by
      rw [card_sdiff_of_subset (mem_onFace.mp hv),F.full.card,hs]
    have hpos : incoming D f v \ S = (active v.val \ S).filter fun l => 0 < f (D v l) := by
      ext l
      simp only [incoming,mem_sdiff,mem_filter]
      tauto
    have hneg : incoming D (-f) v \ S =
        (active v.val \ S).filter fun l => ¬0 < f (D v l) := by
      ext l
      simp only [incoming,mem_sdiff,mem_filter,LinearMap.neg_apply,neg_pos,not_lt]
      by_cases h : l ∈ active v.val
      · have eq : f (D v l) < 0 ↔ f (D v l) ≤ 0 :=
          (lt_iff_le_and_ne).trans (and_iff_left (hf v l h))
        rw [eq]
        tauto
      simp [h,-mem_active]
    unfold a c
    rw [hpos,hneg,card_filter_add_card_filter_not,hc]
  have harr (j l : ℕ) (h : j + l = 3) :
      (3-j).choose (3-1) + (3-l).choose (3-1) =
        1 + 2 * ((3-j).choose (3-0) + (3-l).choose (3-0)) := by
    have : j ≤ 3 := by omega
    have : l ≤ 3 := by omega
    interval_cases j <;> interval_cases l <;> first | omega | decide
  have he := sum_congr (show onFace W b S = onFace W b S from rfl)
    (fun v hv => harr (a v) (c v) (hsum v hv))
  unfold a c at he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    ← F.face_count hs hd hf (by decide : 1 ≤ 3),← F.face_count hs hd hf.neg (by decide : 1 ≤ 3),
    ← F.face_count hs hd hf (by decide : 0 ≤ 3),← F.face_count hs hd hf.neg (by decide : 0 ≤ 3)] at he
  omega


include F in
theorem edge_of_four (hs : S.card = 4) (hx : S ⊆ active x.val) :
    ∃ y : Points W b, Linked x y ∧ S ⊆ active y.val ∧
      ∀ z : Points W b, S ⊆ active z.val → z = x ∨ z = y := by
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (active x.val).card by rw [hs,F.full.card]; decide)
  have he : active x.val = insert a S := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha hx)
    rw [card_insert_of_notMem hn,hs,F.full.card]
  refine ⟨F.next x a,F.linked ha,fun _ h => F.keeps ha (hx h) fun e => hn (e ▸ h),?_⟩
  intro z hz
  by_cases h : a ∈ active z.val
  · exact Or.inl (Subtype.ext (x.property.unique z.property.1.1
      (by rw [he]; exact insert_subset h hz))).symm
  apply Or.inr
  symm
  apply F.unique ha h
  intro k hk ne
  rw [he] at hk
  exact hz ((mem_insert.mp hk).resolve_left ne)

include F in
theorem four_count (hs : S.card = 4) (hx : S ⊆ active x.val) :
    (onFace W b S).card = 2 := by
  obtain ⟨v,hv,hsv,h⟩ := F.edge_of_four hs hx
  have he : onFace W b S = {x,v} := by
    ext z
    rw [mem_onFace,mem_insert,mem_singleton]
    exact ⟨h _,by rintro (rfl|rfl) <;> assumption⟩
  rw [he]
  simp [hv.ne]

include F in
theorem three_count (hs : S.card = 3) :
    (onFace W b S).card = (used W b S).card := by
  let Z := onFace W b S
  let U := used W b S
  have he (v : Points W b) (hv : v ∈ Z) :
      ∑ k ∈ U, (if k ∈ active v.val then 1 else 0 : ℕ) = 2 := by
    have hvs := mem_onFace.mp hv
    have h : U.filter (fun k => k ∈ active v.val) = active v.val \ S := by
      ext k
      rw [mem_filter,mem_sdiff]
      constructor
      · exact fun e => ⟨e.2,(mem_used.mp e.1).1⟩
      exact fun e => ⟨mem_used.mpr ⟨e.2,v,e.1,hvs⟩,e.1⟩
    rw [← card_filter,h,card_sdiff_of_subset hvs,F.full.card,hs]
  have hf (k : I) (hk : k ∈ U) :
      ∑ v ∈ Z, (if k ∈ active v.val then 1 else 0 : ℕ) = 2 := by
    obtain ⟨hn,v,hv,hvs⟩ := mem_used.mp hk
    have h : Z.filter (fun w => k ∈ active w.val) = onFace W b (insert k S) := by
      ext w
      simp only [Z,mem_filter,mem_onFace,insert_subset_iff,and_comm]
    rw [← card_filter,h]
    exact F.four_count (by rw [card_insert_of_notMem hn,hs]) (insert_subset hv hvs)
  have e := sum_congr (show Z = Z from rfl) he
  rw [sum_comm,sum_congr rfl hf,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
  change Z.card = U.card
  omega

include F in
theorem three_bound (hs : S.card = 3) (hx : S ⊆ active x.val) :
    3 ≤ (onFace W b S).card ∧ (onFace W b S).card ≤ 7 := by
  rw [F.three_count hs]
  constructor
  · obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (active x.val).card by rw [hs,F.full.card]; decide)
    have hnew : F.add x k ∉ S := fun h => F.enters hk (hx h)
    have hsub : insert (F.add x k) (active x.val \ S) ⊆ used W b S := by
      apply insert_subset
      · exact mem_used.mpr ⟨hnew,F.next x k,(F.star x).adds _ hk,
          fun _ hl => F.keeps hk (hx hl) fun e => hn (e ▸ hl)⟩
      intro l hl
      obtain ⟨hlv,hln⟩ := mem_sdiff.mp hl
      exact mem_used.mpr ⟨hln,x,hlv,hx⟩
    have h := card_le_card hsub
    rw [card_insert_of_notMem (fun h => F.enters hk (mem_sdiff.mp h).1),
      card_sdiff_of_subset hx,F.full.card,hs] at h
    exact h
  exact (used_le S).trans (by rw [F.labels,hs])


end FiveSlice

end RankCompetition.NR01.Odd.Slice
