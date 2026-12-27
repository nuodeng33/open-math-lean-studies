module

public import RankCompetition.NR01.TransferNinePatterns

/-! In a coordinate system adapted to any chosen label,
all masks containing that label belong to a prescribed
list of twenty possibilities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector}

lemma arrange {S : Finset Label} (h₈ : 8 ∈ S) (hc : S.card = 4) :
    ∃ i j k : Fin 8, i < j ∧ j < k ∧ S = {8,i.castSucc,j.castSucc,k.castSucc} := by
  let T := S.erase 8
  have ht : T.card = 3 := by rw [show T = S.erase 8 from rfl,card_erase_of_mem h₈,hc]
  let e := T.orderIsoOfFin ht
  let f := fun a : Fin 3 => (e a).val
  have hf : StrictMono f := fun _ _ h => e.strictMono h
  have he (a : Fin 3) : (f a).val < 8 := by
    have hn : f a ≠ 8 := (mem_erase.mp (e a).property).1
    rw [Ne,Fin.ext_iff] at hn
    omega
  have hi : f 0 < f 1 := hf (by decide)
  have hj : f 1 < f 2 := hf (by decide)
  refine ⟨⟨_,he 0⟩,⟨_,he 1⟩,⟨_,he 2⟩,hi,hj,?_⟩
  have hh : ({f 0,f 1,f 2} : Finset Label) ⊆ T :=
    insert_subset (e 0).property (insert_subset (e 1).property
      (singleton_subset_iff.mpr (e 2).property))
  have hx : T = {f 0,f 1,f 2} := (eq_of_subset_of_card_le hh (by
    rw [ht,show ({f 0,f 1,f 2} : Finset Label).card = 3 from
      card_eq_three.mpr ⟨_,_,_,hi.ne,(hi.trans hj).ne,hj.ne,rfl⟩])).symm
  exact (insert_erase h₈).symm.trans (congrArg (insert (8:Label)) hx)

lemma extend (p : Equiv.Perm (Fin 8)) : ∃ u : Equiv.Perm Label, u 8 = 8 ∧
    ∀ i : Fin 8, u i.castSucc = (p i).castSucc := by
  let u : Label → Label := fun i => if h : i.val < 8 then (p ⟨i.val,h⟩).castSucc else 8
  have hu : Function.Injective u := by
    intro i j he
    unfold u at he
    split at he <;> split at he
    · exact Fin.ext (congrArg (@Fin.val 8) (p.injective (Fin.castSucc_injective _ he)))
    · exact False.elim (Fin.castSucc_ne_last _ he)
    · exact False.elim (Fin.castSucc_ne_last _ he.symm)
    apply Fin.ext
    omega
  refine ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu),rfl,fun i => ?_⟩
  change u i.castSucc = _
  simp [u]

theorem projected (F : FullNine W b) (l : Label) :
    ∃ (e : Equiv.Perm Label) (a : Bool), e 8 = l ∧
      ∀ v : Points W b, 8 ∈ mask e v → code ((mask e v).erase 8) ∈ pool a := by
  obtain ⟨C⟩ := chart_exists b l F.dim
  obtain ⟨e,he,hm⟩ := ordered l C.slope
  have ho : Ordered W b e (C.word e) := chart_order C he hm F.simple
  obtain ⟨a,p,hp⟩ := two_patterns _ (C.balanced F he hm)
  obtain ⟨u,hu,hp'⟩ := extend p
  let g := u.symm.trans e
  have hg : g 8 = l := by simp [g,show u.symm 8 = 8 from u.symm_apply_eq.mpr hu.symm,he]
  refine ⟨g,a,hg,fun v hv => ?_⟩
  have h₈ : 8 ∈ mask e v := by rw [mem_mask,he,← hg,← mem_mask];exact hv
  obtain ⟨i,j,k,hij,hjk,h⟩ := arrange h₈ (mask_size e (F.simple v) F.dim)
  have hh := ho v i j k hij hjk h
  have heq : mask g v = (mask e v).image u := by simp [mask,g,image_image,Function.comp_def]
  have hn (i : Fin 8) : i.castSucc ≠ (8:Label) := Fin.castSucc_ne_last _
  rw [heq,h,image_insert,image_insert,image_insert,image_singleton,hu,hp',hp',hp',
    erase_insert (by simp [Ne.symm (hn (p i)),Ne.symm (hn (p j)),Ne.symm (hn (p k))])]
  change code (insert _ (insert _ (insert _ ∅))) ∈ _
  rw [code_insert,code_insert,code_insert,code_empty,Nat.or_zero,← Nat.or_assoc]
  exact hp.2 _ _ _ hij hjk hh.1 hh.2

end RankCompetition.NR01.Odd.Nine
