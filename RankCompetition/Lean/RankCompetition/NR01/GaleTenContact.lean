module

public import RankCompetition.NR01.GaleTenPorts

/-!
# Counting side directions at a marked triple
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

theorem pair_order (h : C.Ready P) (hs : I ⊆ P.L)
    (hu : i ∈ I) (hv : j ∈ I) (hz : l ∈ I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hk : k ∈ P.T) (hf : C.Within P I k)
    (h₁ : C.dst P i k = C.src P i + 1) (h₂ : C.src P j = C.dst P j k + 1) :
    Around (C.src P i) (C.src P j) (C.src P l) := by
  have hi := hs hu
  have hj := hs hv
  have hl := hs hz
  have hi' := hf _ hu
  have hj' := hf _ hv
  have hl' := hf _ hz
  have hd := double_of_steps (C.dst_chain h hi hj hk hij hi' hj')
    (C.dst_chain h hi hl hk hil hi' hl') (C.dst_chain h hj hl hk hjl hj' hl')
    h₁ h₂ (C.dst_det h hi hj hl hk hi' hj' hl')
  exact (Chart.length_order _ _ _).mpr ⟨lt_of_lt_of_le (by decide) hd.1,hd.2.1⟩

theorem opposite_gap (h : C.Ready P) (hs : I ⊆ P.L) (ht : I.card = 3)
    (hu : i ∈ I) (hv : j ∈ I) (hz : l ∈ I) (hij : i ≠ j) (hil : i ≠ l)
    (hk : k ∈ P.T) (hf : C.Within P I k) (hm : m ∈ P.T) (hg : C.Within P I m)
    (h₁ : C.dst P i k = C.src P i + 1) (h₂ : C.src P j = C.dst P j k + 1)
    (h₃ : C.src P i = C.dst P i m + 1) (h₄ : C.dst P l m = C.src P l + 1)
    (hne : ¬C.touching P I) : False := by
  by_cases he : j = l
  · subst l
    obtain ⟨v,hv',hn⟩ := exists_mem_notMem_of_card_lt_card (s:=({i,j} : Face)) (t:=I)
      (by rw [ht,card_insert_of_notMem (by simp [hij]),card_singleton];decide)
    simp only [mem_insert,mem_singleton,not_or] at hn
    have ha := C.pair_order h hs hu hv hv' hij (Ne.symm hn.1) (Ne.symm hn.2) hk hf h₁ h₂
    have hb := C.pair_order h hs hv hu hv' hij.symm (Ne.symm hn.2) (Ne.symm hn.1) hm hg h₄ h₃
    exact ha.reverse hb.rotate
  have hi := hs hu
  have hj := hs hv
  have hl := hs hz
  exact alternate_steps (C.dst_chain h hl hi hm hil.symm (hg _ hz) (hg _ hu))
    (C.dst_chain h hl hj hm (Ne.symm he) (hg _ hz) (hg _ hv))
    (C.dst_chain h hi hj hm hij (hg _ hu) (hg _ hv)) h₄ h₃
    (C.dst_det h hl hi hj hm (hg _ hz) (hg _ hu) (hg _ hv))
    (C.dst_chain h hi hj hk hij (hf _ hu) (hf _ hv))
    (C.dst_chain h hi hl hk hil (hf _ hu) (hf _ hz))
    (C.dst_chain h hj hl hk he (hf _ hv) (hf _ hz)) h₁ h₂
    (C.dst_det h hi hj hl hk (hf _ hu) (hf _ hv) (hf _ hz))
    (fun hd => hne ⟨j,hv,l,hz,hd⟩)

theorem partnerPort (_hi : i ∈ C.ports P I k) (hc : 2 ≤ (C.ports P I k).card) :
    ∃ j ∈ I, i ≠ j ∧ C.Supplies P j k := by
  obtain ⟨j,hj,he⟩ := exists_mem_notMem_of_card_lt_card
    (s:={i}) (t:=C.ports P I k) (by rw [card_singleton];omega)
  exact ⟨j,(mem_filter.mp hj).1,Ne.symm (mt mem_singleton.mpr he),(mem_filter.mp hj).2⟩

theorem forced_same (h : C.Ready P) (hs : I ⊆ P.L) (ht : I.card = 3)
    (hk : k ∈ P.T) (hf : C.Within P I k) (hm : m ∈ P.T) (hg : C.Within P I m)
    (hp : 2 ≤ (C.ports P I k).card) (hq : 2 ≤ (C.ports P I m).card)
    (hne : ¬C.touching P I) : k = m := by
  by_contra hkm
  have hsub : C.ports P I k ∪ C.ports P I m ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : 0 < (C.ports P I k ∩ C.ports P I m).card := by
    have := card_le_card hsub
    have := card_union_add_card_inter (C.ports P I k) (C.ports P I m)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
  obtain ⟨j,hj,hij,hj'⟩ := C.partnerPort hi₁ hp
  obtain ⟨l,hl,hil,hl'⟩ := C.partnerPort hi₂ hq
  have hi := (mem_filter.mp hi₁).1
  have h₁ := C.dst_chain h (hs hi) (hs hj) hk hij (hf _ hi) (hf _ hj)
  have h₂ := C.dst_chain h (hs hi) (hs hl) hm hil (hg _ hi) (hg _ hl)
  have hd : C.dst P i k ≠ C.dst P i m := fun he =>
    hkm (C.out_inj (hs hi) (hs hi) hk hm (C.tag_inj (hf _ hi) (hg _ hi) he)).2
  rcases double_unique h₁ h₂ (C.side_dst (mem_filter.mp hi₁).2 (hf _ hi))
    (C.side_dst hj' (hf _ hj)) (C.side_dst (mem_filter.mp hi₂).2 (hg _ hi))
    (C.side_dst hl' (hg _ hl)) hd with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · exact C.opposite_gap h hs ht hi hj hl hij hil hk hf hm hg ha hb hc hd hne
  exact C.opposite_gap h hs ht hi hl hj hil hij hm hg hk hf hc hd ha hb hne

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

theorem supply_total (P : C.Cell) (I : Face) :
    ∑ i ∈ I, (C.exits P i).card = ∑ k ∈ P.T, (C.ports P I k).card := by
  have he : ∑ i ∈ I, ∑ k ∈ P.T, (if C.Supplies P i k then 1 else 0 : ℕ) =
      ∑ k ∈ P.T, ∑ i ∈ I, (if C.Supplies P i k then 1 else 0 : ℕ) := sum_comm
  simpa only [ports,exits,sum_boole,Nat.cast_id] using he

theorem supply_bound (h : C.Ready P) (hs : I ⊆ P.L) (ht : I.card = 3)
    (hne : ¬C.touching P I) :
    (∑ i ∈ I, (C.exits P i).card) ≤ P.T.card + 1 +
      (P.T.filter (fun k => ¬C.Within P I k)).card := by
  have h₁ : (P.T.filter (fun k => C.Within P I k ∧ 2 ≤ (C.ports P I k).card)).card ≤ 1 := by
    rw [card_le_one_iff]
    intro k l hk hl
    obtain ⟨hk,hf,hp⟩ := mem_filter.mp hk
    obtain ⟨hl,hg,hq⟩ := mem_filter.mp hl
    exact C.forced_same h hs ht hk hf hl hg hp hq hne
  rw [C.supply_total]
  calc
    _ ≤ ∑ k ∈ P.T, (1 + (if C.Within P I k ∧ 2 ≤ (C.ports P I k).card then 1 else 0) +
        if ¬C.Within P I k then 1 else 0) := by
      refine sum_le_sum fun k hk => ?_
      have := C.ports_size h hs hk
      by_cases hc : C.Within P I k <;>
        by_cases hq : 2 ≤ (C.ports P I k).card <;> simp [hc,hq] <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,sum_boole]
      exact Nat.add_le_add_right (Nat.add_le_add_left h₁ _) _

theorem two_exits (h : C.Ready P) (hi : i ∈ P.L)
    (hne : ∀ j ∈ P.L, ¬nextTo (C.src P i) (C.src P j)) :
    2 ≤ (C.exits P i).card := by
  let a := C.src P i
  have fire (x : Fin 40) (hx : nextTo a x) : ∃ k ∈ C.exits P i, C.Emits P i k x := by
    have hu : x ∉ C.indices P := by
      intro hg
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact hne j hj hx
    obtain ⟨k,hk,he⟩ := C.leaves h hi hx hu
    exact ⟨k,mem_filter.mpr ⟨hk,x,hx,hu,he⟩,he⟩
  obtain ⟨k,hk,h₁⟩ := fire (a+1) (Or.inl rfl)
  obtain ⟨l,hl,h₂⟩ := fire (a-1) (Or.inr (sub_add_cancel _ _).symm)
  have hkl : k ≠ l := by
    rintro rfl
    have hb : a-1 ∉ C.indices P := by
      intro he
      obtain ⟨j,hj,hj'⟩ := mem_image.mp he
      exact hne j hj (Or.inr (by rw [hj',sub_add_cancel]))
    have he := C.emit_unique h hi (mem_filter.mp hk).1 h₁ h₂ hb
    exact (Cubic.cyclic_step C.three a).2 (by rw [he,sub_add_cancel])
  have hsub : ({k,l} : Face) ⊆ C.exits P i := insert_subset hk (singleton_subset_iff.mpr hl)
  exact (card_eq_two.mpr ⟨_,_,hkl,rfl⟩ : ({k,l} : Face).card = 2).symm.le.trans (card_le_card hsub)

theorem fail_count (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i) :
    (P.T.filter (fun k => ¬C.Within P P.L k)).card ≤ 1 := by
  have miss (k : Label) (hk : k ∈ P.T) (hh : ¬C.Within P P.L k) :
      C.out P i k ∈ C.lost (P.v i) := by
    refine mem_sdiff.mpr ⟨mem_neighbors.mpr (C.edge (C.initial hi hk)),fun he => hh ?_⟩
    intro j hj
    by_cases e : i = j
    · exact e ▸ he
    exact hf j hj e k hk
  apply card_le_one_iff.mpr
  intro k l hk hl
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  obtain ⟨hl,hl'⟩ := mem_filter.mp hl
  exact C.pivot_inj (C.initial hi hk) (C.initial hi hl)
    (card_le_one_iff.mp (h i hi).2.2 (miss k hk hk') (miss l hl hl'))

theorem contact_three (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 3) : C.touching P P.L := by
  by_contra he
  have hb := C.supply_bound h (Subset.refl _) ht he
  have hd : P.T.card = 3 := by
    have hh {I : Type} [Fintype I] {W : Submodule ℝ (I → ℝ)} {c : I → ℝ}
        (Q : Packet W c) : Q.T.card = Q.U.card - Q.L.card := card_sdiff_of_subset Q.subset
    rw [hh,P.big,C.dim,ht]
  have ha : ∑ _i ∈ P.L, 2 ≤ ∑ j ∈ P.L, (C.exits P j).card :=
    sum_le_sum fun j hj => C.two_exits h hj (fun k hk hd => he ⟨j,hj,k,hk,hd⟩)
  rw [sum_const,smul_eq_mul,ht] at ha
  have := C.fail_count h hi hf
  have := ha.trans hb
  omega

theorem contact_four (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 4) : C.touching P (P.L.erase i) := by
  let I := P.L.erase i
  have hs : I ⊆ P.L := erase_subset _ _
  have hc : I.card = 3 := by unfold I; rw [card_erase_of_mem hi,ht]
  by_contra hne
  have hb := C.supply_bound h hs hc hne
  have hw : (P.T.filter (fun k => ¬C.Within P I k)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hk,hg⟩ := mem_filter.mp hk
    exact hg fun j hj => hf j (hs hj) (mem_erase.mp hj).1.symm k hk
  rw [hw,card_empty,C.transverse_size ht] at hb
  have one (j : Label) (hj : j ∈ I) : 1 ≤ (C.exits P j).card := by
    have hold (a : Fin 40) (ha : nextTo (C.src P j) a) (he : a ≠ C.src P i) :
        0 < (C.exits P j).card := by
      have hn : a ∉ C.indices P := by
        intro hm
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
        exact hne ⟨j,hj,l,mem_erase.mpr ⟨fun h => he (congrArg (C.src P) h),hl⟩,ha⟩
      obtain ⟨k,hk,he⟩ := C.leaves h (hs hj) ha hn
      exact card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,a,ha,hn,he⟩⟩
    by_cases e : C.src P j + 1 = C.src P i
    · refine hold (C.src P j - 1) (Or.inr (sub_add_cancel _ _).symm) ?_
      intro he
      exact (Cubic.cyclic_step C.three (C.src P j)).2
        (by rw [e,← he,sub_add_cancel])
    exact hold _ (.inl rfl) e
  have sep : ∃ j ∈ I, C.src P j ≠ C.src P i + 1 ∧ C.src P j ≠ C.src P i - 1 := by
    by_contra! hh
    have sub : I.image (C.src P) ⊆ {C.src P i + 1,C.src P i - 1} := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (hh j hj)
    have hle := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_image_of_injOn (fun _ hi _ hj he => C.src_inj h (hs hi) (hs hj) he),
      card_singleton,hc] at hle
    omega
  obtain ⟨j,hj,hf,hg⟩ := sep
  have htwo := C.two_exits h (hs hj) (by
    intro l hl he
    by_cases e : l = i
    · subst l
      exact he.elim (fun e => hg (by rw [e,add_sub_cancel_right])) hf
    exact hne ⟨j,hj,l,mem_erase.mpr ⟨e,hl⟩,he⟩)
  have he : ∑ _ ∈ I, 1 < ∑ j ∈ I, (C.exits P j).card :=
    sum_lt_sum one ⟨j,hj,htwo⟩
  rw [sum_const,smul_eq_mul,hc] at he
  exact (by decide : ¬ (3:ℕ)*1 < 2+1+0) (he.trans_le hb)

end Scene

end RankCompetition.NR01.Odd.Ten
