module

public import RankCompetition.NR01.ShadowCount

/-!
# Propagation of a matching from the vertices away from one star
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

def Fits (p : I → I) (A : Finset I) : Prop := ∀ i, p i ∈ A ↔ i ∉ A

def Uses (p : I → I) (x : Points W b) : Prop :=
  Fits p (active x.val) ∧ ∀ k ∈ active x.val, F.add x k = p k

variable {p : I → I} {A B : Finset I}

omit [Fintype I] in
theorem Fits.unique (h : Fits p A) (h' : Fits p B) (hs : A ⊆ B) : A = B := by
  refine Subset.antisymm hs ?_
  intro k hk
  by_contra hn
  exact (h' k).mp (hs ((h k).mpr hn)) hk

omit [Fintype I] in
theorem Fits.flip (h : Fits p A) (hp : Function.Involutive p) (hi : i ∈ A) :
    Fits p (insert (p i) (A.erase i)) := by
  have hn : p i ∉ A := fun e => (h i).mp e hi
  have hne : p i ≠ i := fun e => hn (e.symm ▸ hi)
  intro k
  by_cases hki : k = i
  · subst k
    simp [hne.symm]
  by_cases hkp : k = p i
  · subst k
    simp [hp i,hne.symm]
  have hi' : p k ≠ i := fun e => hkp ((hp k).symm.trans (congrArg p e))
  have hp' : p k ≠ p i := fun e => hki (hp.injective e)
  simp [hi',hp',hki,hkp,h k]

theorem pairing (h : F.Distinct x) :
    ∃ p : I → I, Function.Involutive p ∧ F.Uses p x := by
  have he (k : I) : ∃ l, k ∉ active x.val → l ∈ active x.val ∧ F.add x l = k := by
    by_cases hk : k ∈ active x.val
    · exact ⟨k,fun hn => (hn hk).elim⟩
    obtain ⟨l,hl,he⟩ := F.onto h hk
    exact ⟨l,fun _ => ⟨hl,he⟩⟩
  choose q hq using he
  let p (k : I) := if k ∈ active x.val then F.add x k else q k
  refine ⟨p,?_,?_,fun k hk => by simp [p,hk,-mem_active]⟩
  · intro k
    by_cases hk : k ∈ active x.val
    · have hn := F.enters hk
      have heq : q (F.add x k) = k :=
        h (hq _ hn).1 hk (hq _ hn).2
      simp [p,hk,hn,heq,-mem_active]
    obtain ⟨hm,heq⟩ := hq k hk
    simp [p,hk,hm,heq,-mem_active]
  · intro k
    by_cases hk : k ∈ active x.val
    · simp [p,hk,F.enters hk,-mem_active]
    simp [p,hk,(hq _ hk).1,-mem_active]

theorem use_next (hp : Function.Involutive p) (hx : F.Uses p x)
    (hi : i ∈ active x.val) (hy : F.Distinct (F.next x i)) :
    F.Uses p (F.next x i) := by
  have he := F.exchange hi
  have hf : F.Distinct x := by
    intro k hk l hl e
    exact hp.injective ((hx.2 k hk).symm.trans (e.trans (hx.2 l hl)))
  constructor
  · rw [he,hx.2 _ hi]
    exact hx.1.flip hp hi
  intro k hk
  rw [he] at hk
  rcases mem_insert.mp hk with rfl | h
  · rw [F.back_add hi,hx.2 _ hi,hp i]
  obtain ⟨hne,hk'⟩ := mem_erase.mp h
  exact (F.stable hi hf hy hk' hne).trans (hx.2 _ hk')

/-- Starting at a paired vertex of depth at least three, every paired
five-set of depth at least two occurs. Only the final step may reach depth
two. -/
theorem realize (hp : Function.Involutive p) (hx : F.Uses p x)
    (h0 : 3 ≤ (active x.val ∩ B).card)
    (hall : ∀ v : Points W b, 3 ≤ (active v.val ∩ B).card → F.Distinct v)
    (hA : Fits p A) (ha : 2 ≤ (A ∩ B).card) :
    ∃ v : Points W b, active v.val = A := by
  let opts := univ.filter fun v : Points W b => F.Uses p v ∧ 3 ≤ (active v.val ∩ B).card
  obtain ⟨v,hv,hm⟩ := opts.exists_min_image (fun v => (active v.val \ A).card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,h0⟩⟩
  obtain ⟨hg,h3⟩ := (mem_filter.mp hv).2
  let E := active v.val \ A
  by_cases he : E.Nonempty
  swap
  · refine ⟨v,hg.1.unique hA ?_⟩
    intro k hk
    by_contra hn
    exact he ⟨k,mem_sdiff.mpr ⟨hk,hn⟩⟩
  have hstep (k : I) (hk : k ∈ E) :
      active (F.next v k).val = insert (p k) ((active v.val).erase k) := by
    have hvk := (mem_sdiff.mp hk).1
    rw [F.exchange hvk,hg.2 _ hvk]
  have shallow (k : I) (hk : k ∈ E) : (active (F.next v k).val ∩ B).card ≤ 2 := by
    by_contra! h
    have hl : 3 ≤ (active (F.next v k).val ∩ B).card := h
    have hnew := F.use_next hp hg (mem_sdiff.mp hk).1 (hall _ hl)
    have hle := hm _ (mem_filter.mpr ⟨mem_univ _,hnew,hl⟩)
    have hpk : p k ∈ A := (hA k).mpr (mem_sdiff.mp hk).2
    have hdiff : active (F.next v k).val \ A = E.erase k := by
      ext l
      rw [hstep k hk]
      by_cases el : l = p k
      · subst l
        simp [E,hpk]
      simp only [E,mem_sdiff,mem_insert,mem_erase,el,false_or]
      tauto
    rw [hdiff] at hle
    exact (card_erase_lt_of_mem hk).not_ge hle
  have signs (k : I) (hk : k ∈ E) : k ∈ B ∧ p k ∉ B := by
    have hu := shallow k hk
    have hvk := (mem_sdiff.mp hk).1
    constructor
    · by_contra hn
      have hsub : active v.val ∩ B ⊆ active (F.next v k).val ∩ B := by
        intro l hl
        obtain ⟨hlv,hlB⟩ := mem_inter.mp hl
        exact mem_inter.mpr ⟨F.keeps hvk hlv (fun e => hn (e ▸ hlB)),hlB⟩
      exact (lt_of_le_of_lt hu h3).not_ge (card_le_card hsub)
    intro hpk
    let T := active v.val ∩ B
    have hnot : p k ∉ T.erase k :=
      fun e => (hg.1 k).mp (mem_inter.mp (mem_erase.mp e).2).1 hvk
    have hsub : insert (p k) (T.erase k) ⊆ active (F.next v k).val ∩ B := by
      apply insert_subset
      · exact mem_inter.mpr ⟨by rw [hstep k hk]; exact mem_insert_self _ _,hpk⟩
      intro l hl
      obtain ⟨hne,hlt⟩ := mem_erase.mp hl
      obtain ⟨hlv,hlB⟩ := mem_inter.mp hlt
      exact mem_inter.mpr ⟨F.keeps hvk hlv hne,hlB⟩
    have hle := (card_le_card hsub).trans hu
    rw [card_insert_of_notMem hnot] at hle
    apply (lt_of_le_of_lt hle h3).not_ge
    change T.card ≤ (T.erase k).card + 1
    by_cases hkt : k ∈ T
    · exact (card_erase_add_one hkt).ge
    rw [erase_eq_of_notMem hkt]
    omega
  obtain ⟨k,hk⟩ := he
  have hbig := (loses_one (B := B) (F.linked (mem_sdiff.mp hk).1)).trans
    (Nat.add_le_add_right (shallow k hk) _)
  have hsub : E ∪ (A ∩ B) ⊆ active v.val ∩ B := by
    intro l hl
    rcases mem_union.mp hl with hl'|hl'
    · exact mem_inter.mpr ⟨(mem_sdiff.mp hl').1,(signs _ hl').1⟩
    obtain ⟨hlA,hlB⟩ := mem_inter.mp hl'
    refine mem_inter.mpr ⟨?_,hlB⟩
    by_contra hn
    have hpl : p l ∈ E :=
      mem_sdiff.mpr ⟨(hg.1 l).mpr hn,fun h => (hA l).mp h hlA⟩
    exact (signs _ hpl).2 ((hp l).symm ▸ hlB)
  have hdis : Disjoint E (A ∩ B) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').1
  have hle := (card_le_card hsub).trans hbig
  rw [card_union_of_disjoint hdis] at hle
  have hsingle := card_erase_add_one hk
  have hempty : E.erase k = ∅ := card_eq_zero.mp (by omega)
  refine ⟨F.next v k,?_⟩
  rw [hstep _ hk]
  apply (hg.1.flip hp (mem_sdiff.mp hk).1).unique hA
  apply insert_subset ((hA k).mpr (mem_sdiff.mp hk).2)
  intro l hl
  by_contra hn
  obtain ⟨hne,hlv⟩ := mem_erase.mp hl
  have hf : l ∈ E.erase k := mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hlv,hn⟩⟩
  simp [hempty] at hf

end FiveSlice

end RankCompetition.NR01.Odd.Slice
