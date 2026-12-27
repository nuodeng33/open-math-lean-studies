module

public import RankCompetition.NR01.TransferNineUnbalanced
public import RankCompetition.NR01.TransferNineRanking

/-! A common reduction for the two lower vertex counts,
using all sign patterns and the largest support frequency. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector}

lemma unique_rows {a : ℕ} (ha : a ∈ candidates) : (possibilities a).Nodup := by
  have h : candidates.all (fun k => decide (possibilities k).Nodup) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ ha)

theorem short_projected (F : Layer W b) (l : Label) :
    ∃ (e : Equiv.Perm Label) (a : ℕ), a ∈ candidates ∧ e 8 = l ∧
      ∀ v : Points W b, 8 ∈ mask e v → code ((mask e v).erase 8) ∈ possibilities a := by
  obtain ⟨C⟩ := chart_exists b l F.dim
  obtain ⟨e,he,hm⟩ := ordered l C.slope
  have ho : Ordered W b e (C.word e) := chart_order C he hm F.simple
  obtain ⟨a,ha,p,hp⟩ := recognize (C.word e)
  obtain ⟨u,hu,hp'⟩ := extend p
  let g := u.symm.trans e
  have hg : g 8 = l := by simp [g,show u.symm 8 = 8 from u.symm_apply_eq.mpr hu.symm,he]
  refine ⟨g,a,ha,hg,fun v hv => ?_⟩
  have h₈ : 8 ∈ mask e v := by rw [mem_mask,he,← hg,← mem_mask];exact hv
  obtain ⟨i,j,k,hij,hjk,h⟩ := arrange h₈ (mask_size e (F.simple v) F.dim)
  have hh := ho v i j k hij hjk h
  have heq : mask g v = (mask e v).image u := by simp [mask,g,image_image,Function.comp_def]
  have hn (i : Fin 8) : i.castSucc ≠ (8:Label) := Fin.castSucc_ne_last _
  rw [heq,h,image_insert,image_insert,image_insert,image_singleton,hu,hp',hp',hp',
    erase_insert (by simp [Ne.symm (hn (p i)),Ne.symm (hn (p j)),Ne.symm (hn (p k))])]
  change code (insert _ (insert _ (insert _ ∅))) ∈ _
  rw [code_insert,code_insert,code_insert,code_empty,Nat.or_zero,← Nat.or_assoc]
  exact hp _ _ _ hij hjk hh.1 hh.2

theorem short_ranked (F : Layer W b) (hs : 26 ≤ Fintype.card (Points W b)) :
    ∃ (e : Equiv.Perm Label) (a : ℕ) (L : List ℕ), a ∈ candidates ∧
      Ranked (family W b e) ∧ L.Sublist (possibilities a) ∧ L.Nodup ∧
      (usingLabel (family W b e) 8).card = L.length ∧ 12 ≤ L.length ∧
      4*Fintype.card (Points W b) ≤ 9*L.length ∧
      word (family W b e) = columns L := by
  obtain ⟨l,_,hl⟩ := univ.exists_max_image (frequency W b) univ_nonempty
  obtain ⟨e,a,ha,he,hp⟩ := short_projected F l
  let V := family W b e
  have hr : Ranked V := by
    intro i
    unfold V
    rw [change_frequency,change_frequency,he]
    exact hl (e i) (mem_univ _)
  let P := (tops V).image code
  let L := (possibilities a).filter (fun i => decide (i ∈ P))
  have hnd : L.Nodup := List.Nodup.filter _ (unique_rows ha)
  have hL : L.toFinset = P := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun hi => ⟨?_,hi⟩⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    obtain ⟨hS,h₈⟩ := mem_filter.mp hS
    obtain ⟨v,rfl⟩ := mem_family.mp hS
    exact hp v h₈
  have hc : (usingLabel V 8).card = L.length := by
    rw [← List.toFinset_card_of_nodup hnd,hL]
    unfold P
    rw [card_image_of_injective _ code_inj,top_count]
  have hv := (regular F e).large hr
  rw [family_size,hc] at hv
  exact ⟨e,a,L,ha,hr,List.filter_sublist,hnd,hc,by omega,hv,(regular F e).recover hnd hL⟩

end RankCompetition.NR01.Odd.Nine
