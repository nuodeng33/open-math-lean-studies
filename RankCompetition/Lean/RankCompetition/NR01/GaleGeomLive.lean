module

public import RankCompetition.NR01.GaleGeomSignal

/-!
# Small supports cannot vanish on all factor columns
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n : ℕ} [NeZero n] {p : Pair n 9}


open Transfer.Incidence

theorem four_uses (p : Pair n 9) (hn : 25 ≤ n)
    {V : Fin n → Label → ℝ} (hv : ∀ i k, 0 ≤ V i k)
    (he : ∀ i j, ∑ k, p.H i k * V j k = G i j) (k : Label) :
    4 ≤ (univ.filter fun i => V i k ≠ 0).card := by
  have hp := room_bound (by omega : 3 ≤ n) p.h_nn hv one_pos
    (fun i j => (he i j).trans (one_mul _).symm) {k}
  have h8 : ({k} : Face)ᶜ.card = 8 := by
    rw [card_compl,card_singleton,Fintype.card_fin]
  rw [h8] at hp
  have hm : (missing V {k}).card ≤ 20 :=
    hp.trans ((room_small (by decide) (by decide)).trans (by decide))
  have hsize := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => V i k = 0)
  simp only [missing,mem_singleton,forall_eq] at hm
  rw [card_univ,Fintype.card_fin] at hsize
  change 4 ≤ (univ.filter fun i => ¬ V i k = 0).card
  omega

theorem two_negative (p : Pair n 9) (hn : 25 ≤ n) {v : Label → ℝ}
    (hnz : v ≠ 0) (h : p.flip.image v = 0) :
    2 ≤ (univ.filter fun k => v k < 0).card := by
  by_contra! hle
  obtain ⟨k,hk⟩ : ∃ k, v k < 0 := by
    by_contra! hm
    exact hnz (p.flip.nonnegative_kernel hm h)
  have hpos (l : Label) (hl : l ≠ k) : 0 ≤ v l := by
    by_contra! ht
    exact hl (card_le_one.mp (Nat.le_of_lt_succ hle)
      l (mem_filter.mpr ⟨mem_univ _,ht⟩) k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  let V (i : Fin n) (l : Label) := p.U i l + (p.U i k / (-v k)) * v l
  have hz (i : Fin n) : V i k = 0 := by
    unfold V
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hk.ne,add_neg_cancel]
  have hv (i : Fin n) (l : Label) : 0 ≤ V i l := by
    by_cases e : l = k
    · rw [e,hz]
    exact add_nonneg (p.u_nn _ _) (mul_nonneg
      (div_nonneg (p.u_nn _ _) (neg_pos.mpr hk).le) (hpos _ e))
  have he (i j : Fin n) : ∑ l, p.H i l * V j l = G i j := by
    have h0 : ∑ l, p.H i l * v l = 0 := congrFun h i
    simp only [V,mul_add,sum_add_distrib]
    rw [show (∑ l, p.H i l * p.U j l) = G i j from p.flip.prod i j]
    have ht : (∑ l, p.H i l * (p.U j k / -v k * v l)) = 0 := by
      rw [← mul_zero (p.U j k / -v k),← h0,mul_sum]
      exact sum_congr rfl fun l _ => mul_left_comm _ _ _
    rw [ht,add_zero]
  have hc := four_uses p hn hv he k
  simp [hz] at hc

theorem signal_ne (p : Pair n 9) (hn : 25 ≤ n) {q : Form}
    {S : Face} (hs : S.card ≤ 3) (h : ∀ k ∉ S, coef q k = 0)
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

theorem coordinate_live (p : Pair n 9) (hn : 25 ≤ n) (k : Label) :
    ∃ z ∈ kernel p, z k ≠ 0 := by
  by_contra! hz
  let q : Form := LinearMap.proj k
  have h : Descends p q := hz
  have hne : signal p q ≠ 0 := by
    obtain ⟨j,hj⟩ := p.h_pos k
    exact fun e => hj.ne' (congrFun e j)
  let A := univ.filter fun i => p.U i k ≠ 0
  have hall := four_uses p hn p.u_nn (fun i j => p.flip.prod i j) k
  have hs : A.image Fin.rev ⊆ univ.filter fun i => signal p q i = 0 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have he : p.image (p.H i.rev) i = 0 := by
      rw [p.image_H,column,← rev_entry]
      exact (Odd.Cubic.zero_at (by omega)).mpr (Or.inl rfl)
    exact mem_filter.mpr ⟨mem_univ _,(mul_eq_zero.mp
      (p.image_vanish (p.h_nn i.rev) he k)).resolve_left (mem_filter.mp hi).2⟩
  have hrev : Function.Injective (@Fin.rev n) := fun i j e =>
    (Fin.rev_rev i).symm.trans ((congrArg Fin.rev e).trans (Fin.rev_rev j))
  have hh := (card_le_card hs).trans (h.few hne)
  rw [card_image_of_injective _ hrev] at hh
  exact (show 2 < A.card from lt_of_lt_of_le (by decide) hall).not_ge hh


end RankCompetition.NR01.Gale
