module

public import RankCompetition.NR01.TransferNineFrame
public import RankCompetition.NR01.TransferScaleSubset

/-! A positive normalization supported on a clean simplex
has at least four labels because the opposite lift is simple.
Two disjoint pairs of labels cannot account for all twenty-nine
selected positions when each pair can vanish on at most fourteen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Pair

open Slice RankCompetition.NR01.Transfer.Incidence

variable {n : ℕ} [NeZero n] (p : Pair n 9)

theorem nine_equal (hn : 29 ≤ n) : 9 + 3 ≤ finrank ℝ p.space + finrank ℝ p.flip.space := by
  have h3 : 3 ≤ n := by omega
  rw [← p.mass_dim h3,← p.flip.mass_dim h3,(p.nine_full hn).dim,(p.flip.nine_full hn).dim]

theorem nine_normal (hn : 29 ≤ n) (ho : Odd n)
    (M : Picture n p.dir p.base) (hx : M.space = p.space) (hm : M.mass = p.mass)
    (P : Packet p.dir p.base) (hp : P.Marked M) :
    P.Normalized ∧ 4 ≤ P.L.card := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨F,hX,hF,hL⟩ := P.nineFrame M (p.nine_full hn) (Fintype.card_fin 9) (p.no_ray h3) hp
  let u : Fin 9 → ℝ := fun i => if i ∈ F.L then (F.v i i)⁻¹ else 0
  have hu (i) : 0 ≤ u i := by
    by_cases hi : i ∈ F.L
    · simp [u,hi,(F.v_pos i hi).le]
    simp [u,hi]
  have hw (z) (hz : z ∈ M.space) : ∑ i ∈ P.L, u i*z i = M.mass z := by
    rw [← hL,← hF,F.mass_eq ho (hX.symm ▸ hz)]
    exact sum_congr rfl fun i hi => by simp [u,hi,div_eq_mul_inv,mul_comm]
  have he (z) (hz : z ∈ p.space) : weight u z = p.mass z := by
    rw [weight_apply,← hm,← hw z (hx.symm ▸ hz)]
    symm
    exact sum_subset (subset_univ P.L) fun i _ hi => by simp [u,hL,hi]
  obtain ⟨x,ht⟩ := p.opposite_vertex h3 (p.nine_equal hn) hu he
  have hs : P.Lᶜ ⊆ active u := by
    intro i hi
    exact mem_active.mpr (by simp [u,hL,mem_compl.mp hi])
  have hc := card_le_card (hs.trans ht)
  rw [card_compl,Fintype.card_fin,(p.flip.nine_full hn).card] at hc
  exact ⟨⟨u,fun z => (hw _ (M.mem z)).trans (M.norm z)⟩,by omega⟩

theorem nine_two (hn : 29 ≤ n) {L : Finset (Fin 9)} (hl : 4 ≤ L.card) :
    ∃ y : Points p.dir p.base, 2 ≤ (L \ active y.val).card := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨e,he⟩ := p.representatives h3
  let V := fun j => (e j).val
  have hh (i j) : ∑ l, p.U i l * V j l = (1:ℝ)*Gon.G i j := by
    obtain ⟨hv,hm⟩ := (p.normalized h3 _).mp (e j).property.1.1
    change Gon.mass n (p.image (e j).val) = 1 at hm
    have hpr : Gon.point n (p.image (e j).val) = Gon.root j := he j
    rw [one_mul]
    change p.image (e j).val i = Gon.column j i
    rw [Gon.coordinates h3 (p.image_mem hv) i,Gon.coordinates h3 (Gon.column_mem j) i,
      hm,hpr,Gon.mass_column h3,Gon.point_column h3]
  have hf (S : Finset (Fin 9)) (hs : S.card = 2) : (missing V S).card ≤ 14 := by
    have ht := room_bound h3 p.u_nn (V := V) (fun j => (e j).property.1.2)
      zero_lt_one hh S
    rw [card_compl,Fintype.card_fin,hs] at ht
    exact ht.trans (show room (9-2) ≤ 14 from room_small (by decide) (by decide))
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq hl
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hc
  let T := missing V {a,b} ∪ missing V {c,d}
  have ht : T.card ≤ 28 :=
    (card_union_le _ _).trans (Nat.add_le_add (hf _ (by simp [hab])) (hf _ (by simp [hcd])))
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (s := T)
    (t := univ) (by rw [card_univ,Fintype.card_fin];omega)
  have hu : V i a ≠ 0 ∨ V i b ≠ 0 := by
    by_contra! h
    exact hi (mem_union_left _ (by simp [missing,h.1,h.2]))
  have hv : V i c ≠ 0 ∨ V i d ≠ 0 := by
    by_contra! h
    exact hi (mem_union_right _ (by simp [missing,h.1,h.2]))
  refine ⟨e i,?_⟩
  have hp {j k : Fin 9} (hj : j ∈ ({a,b,c,d} : Finset (Fin 9)))
      (hk : k ∈ ({a,b,c,d} : Finset (Fin 9))) (hne : j ≠ k)
      (hj' : V i j ≠ 0) (hk' : V i k ≠ 0) : 2 ≤ (L \ active (e i).val).card :=
    one_lt_card.mpr ⟨j,mem_sdiff.mpr ⟨hs hj,fun h => hj' (mem_active.mp h)⟩,
      k,mem_sdiff.mpr ⟨hs hk,fun h => hk' (mem_active.mp h)⟩,hne⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact hp (by simp) (by simp) hac hu hv
  · exact hp (by simp) (by simp) had hu hv
  · exact hp (by simp) (by simp) hbc hu hv
  exact hp (by simp) (by simp) hbd hu hv

end RankCompetition.NR01.Odd.Pair
