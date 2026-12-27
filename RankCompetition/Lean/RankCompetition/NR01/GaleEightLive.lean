module

public import RankCompetition.NR01.GaleEightSignal

/-!
# Small supports cannot vanish on all factor columns
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

theorem signal_ne (p : Pair n m) (hn : Viable n m) {q : Form m}
    {S : Face m} (hs : S.card ≤ 3) (h : ∀ k ∉ S, coef q k = 0)
    (hne : ∃ k, coef q k ≠ 0) : signal p q ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := hne
  have hq : coef q ≠ 0 := fun e => hk (congrFun e k)
  have he : p.flip.image (coef q) = 0 := by
    funext i
    rw [p.flip.image_apply,Pi.zero_apply]
    calc
      _ = ∑ l, coef q l * p.H i l := sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := (expand_form q _).trans (congrFun hz i)
  have hl := two_negative p hn hq he
  have hr := two_negative p hn (neg_ne_zero.mpr hq) (by rw [map_neg,he,neg_zero])
  let A := univ.filter fun i => coef q i < 0
  let B := univ.filter fun i => (-coef q) i < 0
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hi).2.not_gt (neg_neg_iff_pos.mp (mem_filter.mp hj).2)
  have hsub : A ∪ B ⊆ S := by
    intro i hi
    by_contra hn'
    rcases mem_union.mp hi with h'|h'
    · exact (mem_filter.mp h').2.ne (h i hn')
    exact (neg_neg_iff_pos.mp (mem_filter.mp h').2).ne' (h i hn')
  have hh := (card_le_card hsub).trans hs
  rw [card_union_of_disjoint hd] at hh
  change 2 ≤ A.card at hl
  change 2 ≤ B.card at hr
  omega

theorem coordinate_live (p : Pair n m) (hn : Viable n m) (k : Label m) :
    ∃ z ∈ kernel p, z k ≠ 0 := by
  by_contra! hz
  let q : Form m := LinearMap.proj k
  have h : Descends p q := hz
  have hne : signal p q ≠ 0 := by
    obtain ⟨j,hj⟩ := p.h_pos k
    exact fun e => hj.ne' (congrFun e j)
  let A := univ.filter fun i => p.U i k ≠ 0
  have hall := three_uses p hn p.u_nn (fun i j => p.flip.prod i j) k
  have hs : A.image Fin.rev ⊆ univ.filter fun i => signal p q i = 0 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have he : p.image (p.H i.rev) i = 0 := by
      rw [p.image_H,column,← rev_entry]
      exact (Odd.Cubic.zero_at (by have := hn.size; omega)).mpr (Or.inl rfl)
    exact mem_filter.mpr ⟨mem_univ _,(mul_eq_zero.mp
      (p.image_vanish (p.h_nn i.rev) he k)).resolve_left (mem_filter.mp hi).2⟩
  have hrev : Function.Injective (@Fin.rev n) := fun i j e =>
    (Fin.rev_rev i).symm.trans ((congrArg Fin.rev e).trans (Fin.rev_rev j))
  have hh := (card_le_card hs).trans (h.few hne)
  rw [card_image_of_injective _ hrev] at hh
  exact (show 2 < A.card from lt_of_lt_of_le (by decide) hall).not_ge hh

end RankCompetition.NR01.Gale.Small
