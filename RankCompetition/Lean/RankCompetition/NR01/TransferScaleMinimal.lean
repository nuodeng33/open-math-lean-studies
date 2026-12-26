module

public import RankCompetition.NR01.TransferScaleTerms

/-! Two live terms in a sparsest family have independent row
profiles and independent column profiles, and cannot have their
supports contained in opposite directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale.Term

variable {n : ℕ} {a b : Term n}

def emptyTerm (n : ℕ) : Term n := ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl⟩

lemma Live.flip (h : a.Live) : a.flip.Live := ⟨h.2,h.1⟩

lemma Efficient.different (h : a.Efficient b) (ha : a.Live) (hb : b.Live) :
    Different a.u b.u := by
  by_contra hh
  obtain ⟨i,hi⟩ := ha.1
  obtain ⟨j,hj⟩ := hb.1
  let t := b.u i/a.u i
  have ht : 0 ≤ t := div_nonneg (b.un i) (a.un i)
  have hu (x) : b.u x = t*a.u x := by
    have he : a.u i*b.u x = a.u x*b.u i := not_not.mp (fun hn => hh ⟨i,x,hn⟩)
    unfold t
    field_simp
    nlinarith only [he]
  let c : Term n := ⟨a.u,fun y => a.v y + t*b.v y,a.un,
    fun y => add_nonneg (a.vn _) (mul_nonneg ht (b.vn _))⟩
  have he : ∀ x y, a.val x y + b.val x y = c.val x y + (emptyTerm n).val x y := by
    intro x y
    simp only [val,hu,c,emptyTerm]
    ring
  have hs : nz c.v ⊆ nz a.v ∪ nz b.v := by
    intro y hy
    by_contra hh
    have h₁ : a.v y = 0 := not_not.mp fun h' =>
      hh (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    have h₂ : b.v y = 0 := not_not.mp fun h' =>
      hh (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    exact (mem_filter.mp hy).2 (by simp [c,h₁,h₂])
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hp : 0 < (nz b.u).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have h₀ : (emptyTerm n).cost = 0 := by simp [cost,emptyTerm,nz]
  have hf := h _ _ he
  rw [h₀] at hf
  change (nz a.u).card + (nz a.v).card + ((nz b.u).card + (nz b.v).card) ≤
    (nz a.u).card + (nz c.v).card + 0 at hf
  omega

lemma Efficient.separate (h : a.Efficient b) (ha : a.Live) :
    Private a.u b.u ∨ Private b.v a.v := by
  by_contra! hh
  obtain ⟨x,hx⟩ := ha.1
  have hu (i) (hi : i ∈ nz a.u) : b.u i ≠ 0 :=
    fun he => hh.1 ⟨i,(mem_filter.mp hi).2,he⟩
  have hv (j) (hj : a.v j = 0) : b.v j = 0 :=
    not_not.mp fun he => hh.2 ⟨j,he,hj⟩
  have hx' : (nz a.u).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image _ (fun i => b.u i/a.u i) hx'
  let t := b.u i/a.u i
  have ht : 0 ≤ t := div_nonneg (b.un i) (a.un i)
  have hle (x) : 0 ≤ b.u x - t*a.u x := by
    apply sub_nonneg.mpr
    rcases (a.un x).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact b.un x
    exact (le_div_iff₀ e).mp (hm _ (mem_filter.mpr ⟨mem_univ _,e.ne'⟩))
  let c : Term n := ⟨a.u,fun y => a.v y + t*b.v y,a.un,
    fun y => add_nonneg (a.vn _) (mul_nonneg ht (b.vn _))⟩
  let d : Term n := ⟨fun x => b.u x - t*a.u x,b.v,hle,b.vn⟩
  have he : ∀ x y, a.val x y + b.val x y = c.val x y + d.val x y := by
    intro x y
    simp only [val,c,d]
    ring
  have hs : nz c.v ⊆ nz a.v := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,fun hz => (mem_filter.mp hy).2 (by simp [c,hz,hv y hz])⟩
  have hw : nz d.u ⊂ nz b.u := by
    have hs : nz d.u ⊆ nz b.u := by
      intro x hx
      have hpos := (d.un x).lt_of_ne (Ne.symm (mem_filter.mp hx).2)
      exact mem_filter.mpr ⟨mem_univ _,(hpos.trans_le
        (sub_le_self (b.u x) (mul_nonneg ht (a.un x)))).ne'⟩
    apply (ssubset_iff_of_subset hs).mpr
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hu _ hi⟩,fun he' => (mem_filter.mp he').2
      (by simp [d,t,div_mul_cancel₀ _ (mem_filter.mp hi).2])⟩
  have hc := card_le_card hs
  have hd := card_lt_card hw
  have hf := h _ _ he
  unfold cost at hf
  rw [show c.u = a.u from rfl,show d.v = b.v from rfl] at hf
  omega

end RankCompetition.NR01.Transfer.Scale.Term
