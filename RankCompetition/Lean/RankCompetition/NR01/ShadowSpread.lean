module

public import RankCompetition.NR01.ShadowClean

/-!
# Three-faces have at most twelve vertices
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

variable {S : Finset I}

def incidentSets (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (S : Finset I) (k : ℕ) :=
  (Sᶜ.powersetCard k).filter fun T => ∃ v : Points W b, S ∪ T ⊆ active v.val

include F in
theorem face_count (hs : S.card = 2)
    {D : Points W b → I → I → ℝ} (hd : Directions D)
    {f : (I → ℝ) →ₗ[ℝ] ℝ} (hf : Good D f) {k : ℕ} (hk : k ≤ 3) :
    (incidentSets W b S k).card = ∑ v ∈ onFace W b S,
      (3 - (incoming D f v \ S).card).choose (3-k) := by
  let t (v : Points W b) := ((active v.val \ S).powersetCard k).filter
    (fun T => incoming D f v \ S ⊆ T)
  have ht (v : Points W b) (hv : v ∈ onFace W b S) (T : Finset I) :
      T ∈ t v ↔ (incoming D f v ⊆ S ∪ T ∧ S ∪ T ⊆ active v.val) ∧ T ⊆ Sᶜ ∧ T.card = k := by
    obtain hvs := mem_onFace.mp hv
    simp only [t,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hT,hc⟩,he⟩
      refine ⟨⟨?_,union_subset hvs (hT.trans sdiff_subset)⟩,
        fun _ hl => mem_compl.mpr (mem_sdiff.mp (hT hl)).2,hc⟩
      intro l hl
      by_cases h : l ∈ S
      · exact mem_union_left _ h
      exact mem_union_right _ (he (mem_sdiff.mpr ⟨hl,h⟩))
    rintro ⟨⟨hi,ha⟩,hn,hc⟩
    refine ⟨⟨fun _ hl => mem_sdiff.mpr
      ⟨ha (mem_union_right _ hl),mem_compl.mp (hn hl)⟩,hc⟩,?_⟩
    intro l hl
    exact (mem_union.mp (hi (mem_sdiff.mp hl).1)).resolve_left (mem_sdiff.mp hl).2
  have he : incidentSets W b S k = (onFace W b S).biUnion t := by
    ext T
    simp only [incidentSets,mem_filter,mem_powersetCard,mem_biUnion]
    constructor
    · rintro ⟨⟨hsT,hc⟩,v,hv⟩
      obtain ⟨w,hw,_⟩ := hd.partition hf F.ray (S ∪ T) ⟨v,hv⟩
      have hm : w ∈ onFace W b S :=
        mem_onFace.mpr fun _ hl => hw.2 (mem_union_left _ hl)
      exact ⟨w,hm,(ht w hm T).mpr ⟨hw,hsT,hc⟩⟩
    rintro ⟨v,hv,hh⟩
    have h' := (ht v hv T).mp hh
    exact ⟨h'.2,v,h'.1.2⟩
  have hdis : (↑(onFace W b S) : Set (Points W b)).PairwiseDisjoint t := by
    intro v hv w hw ne
    apply disjoint_left.mpr
    intro T hvT hwT
    have h := ((ht v hv T).mp hvT).1
    exact ne ((hd.partition hf F.ray (S ∪ T) ⟨v,h.2⟩).unique h ((ht w hw T).mp hwT).1)
  rw [he,card_biUnion hdis]
  refine sum_congr rfl ?_
  intro v hv
  have hcard : (active v.val \ S).card = 3 := by
    rw [card_sdiff_of_subset (mem_onFace.mp hv),F.full.card,hs]
  have hsub : incoming D f v \ S ⊆ active v.val \ S :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  unfold t
  rw [interval_card hsub (hk.trans_eq hcard.symm),hcard]

include F in
theorem pair_few (hs : S.card = 2) : (onFace W b S).card ≤ 12 := by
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
  have h1 : (incidentSets W b S 1).card ≤ 8 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_powersetCard,card_compl,F.labels,hs]
    decide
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
theorem misses_two {L : Finset I} (hL : 3 ≤ L.card) :
    ∃ v : Points W b, 2 ≤ (L \ active v.val).card := by
  obtain ⟨S,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset L)
    (by simp : (∅ : Finset I).card ≤ 3) hL
  obtain ⟨a,c,d,hac,had,hcd,rfl⟩ := card_eq_three.mp hc
  let U := onFace W b {a,c} ∪ onFace W b {a,d} ∪ onFace W b {c,d}
  have hu : U.card ≤ 36 := by
    refine (card_union_le _ _).trans ?_
    have h1 := F.pair_few (S := {a,c}) (by simp [hac])
    have h2 := F.pair_few (S := {a,d}) (by simp [had])
    have h3 := F.pair_few (S := {c,d}) (by simp [hcd])
    have h4 := card_union_le (onFace W b {a,c}) (onFace W b {a,d})
    omega
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card (s := U)
    (t := univ) (by rw [card_univ,F.full.size]; omega)
  have ha : a ∈ L := hs (by simp)
  have hcl : c ∈ L := hs (by simp)
  have hd : d ∈ L := hs (by simp)
  have hh : ¬(a ∈ active v.val ∧ c ∈ active v.val) ∧
      ¬(a ∈ active v.val ∧ d ∈ active v.val) ∧ ¬(c ∈ active v.val ∧ d ∈ active v.val) := by
    simpa [U,insert_subset_iff,-mem_active,and_assoc] using hv
  refine ⟨v,?_⟩
  by_cases h : a ∈ active v.val
  · have hsub : ({c,d} : Finset I) ⊆ L \ active v.val := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
      exact ⟨⟨hcl,fun e => hh.1 ⟨h,e⟩⟩,hd,fun e => hh.2.1 ⟨h,e⟩⟩
    simpa [hcd] using card_le_card hsub
  by_cases h' : c ∈ active v.val
  · have hsub : ({a,d} : Finset I) ⊆ L \ active v.val := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
      exact ⟨⟨ha,h⟩,hd,fun e => hh.2.2 ⟨h',e⟩⟩
    simpa [had] using card_le_card hsub
  have hsub : ({a,c} : Finset I) ⊆ L \ active v.val := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
    exact ⟨⟨ha,h⟩,hcl,h'⟩
  simpa [hac] using card_le_card hsub

end FiveSlice

end RankCompetition.NR01.Odd.Slice
