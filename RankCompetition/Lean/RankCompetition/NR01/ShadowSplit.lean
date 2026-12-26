module

public import RankCompetition.NR01.ShadowChart

/-!
# A nonconsecutive simplex has exactly three vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b)
  (F : FiveSlice W b) (C : Wheel W b) {i j k l : I}

def touching : Prop :=
  ∃ i ∈ P.L, ∃ j ∈ P.L, C.index (P.v j) = C.index (P.v i) + 1

theorem touching_iff : P.Touches (C.picture F M) ↔ P.touching C := by
  unfold Touches touching
  simp only [Wheel.picture,C.spin_iff]

theorem touching_shift (a : Fin 42) : P.touching (C.shift a) ↔ P.touching C := by
  unfold touching
  simp only [Wheel.index_shift]
  have h (p q : Fin 42) : q - a = p - a + 1 ↔ q = p+1 := by
    rw [show p - a + 1 = p + 1 - a by abel,sub_left_inj]
  simp only [h]

theorem touching_back : P.touching C.back ↔ P.touching C := by
  constructor
  · rintro ⟨a,ha,c,hc,he⟩
    rw [Wheel.index_back,Wheel.index_back] at he
    exact ⟨c,hc,a,ha,by
      have h := congrArg Fin.val he
      rw [Fin.val_neg',Fin.val_add,Fin.val_neg'] at h
      apply Fin.ext
      rw [Fin.val_add]
      change _ = (_ + 1) % 42
      change _ = (_ + 1) % 42 at h
      omega⟩
  rintro ⟨a,ha,c,hc,he⟩
  refine ⟨c,hc,a,ha,?_⟩
  rw [Wheel.index_back,Wheel.index_back,he]
  abel

theorem center_ne (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) :
    P.v i ≠ P.v j := by
  intro e
  have he := P.v_zero hj (P.subset hi) hne
  rw [← e] at he
  exact (P.v_pos hi).ne' he

def side (x y : Points W b) : Prop :=
  C.index y = C.index x + 1 ∨ C.index x = C.index y + 1

include C in
private theorem side_data {x y : Points W b} (h : side C x y) :
    ∃ u, (u = x ∨ u = y) ∧
      C.proj x.val + C.proj y.val = (1+Gon.spin 42) * C.proj u.val ∧
      C.proj x.val * C.proj y.val = Gon.spin 42 * C.proj u.val ^ 2 := by
  rcases h with h|h
  · refine ⟨x,Or.inl rfl,?_,?_⟩ <;> rw [C.spin_iff.mpr h] <;> ring
  refine ⟨y,Or.inr rfl,?_,?_⟩ <;> rw [C.spin_iff.mpr h] <;> ring

include M in
theorem not_all_sides (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L) (hk : k ∈ P.T)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (ha : ∀ r ∈ P.L, side C (P.v r) (F.next (P.v r) k)) : False := by
  have hsep {a b' : I} (ha : a ∈ P.L) (hb : b' ∈ P.L) (hn : a ≠ b')
      {v w : Points W b} (hv : v = P.v a ∨ v = F.next (P.v a) k)
      (hw : w = P.v b' ∨ w = F.next (P.v b') k) : C.proj v.val ≠ C.proj w.val := by
    rw [C.law,C.law]
    apply (Gon.root_inj _).ne
    apply C.index.injective.ne
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact P.center_ne ha hb hn
    · exact (P.outside_center F hb hk ha).symm
    · exact P.outside_center F ha hk hb
    exact P.next_injective F ha hb hk hn
  obtain ⟨v,hv,sv,pv⟩ := side_data C (ha _ hi)
  obtain ⟨w,hw,sw,pw⟩ := side_data C (ha _ hj)
  obtain ⟨u,hu,su,pu⟩ := side_data C (ha _ hl)
  have h := P.transverse_det (C.picture F M) F (by decide) (C.marked F M P) hi hk hj hl
  change chordDet (C.proj _) (C.proj _) (C.proj _) (C.proj _) (C.proj _) (C.proj _) = 0 at h
  rw [chordDet,sv,sw,su,pv,pw,pu] at h
  have hspin : IsPrimitiveRoot (Gon.spin 42) 42 := Complex.isPrimitiveRoot_exp _ (by decide)
  have hz : Gon.spin 42 ≠ 0 := Gon.nonzero (by decide : 0 < 42) hspin.pow_eq_one
  have hn : 1 + Gon.spin 42 ≠ 0 := by
    intro e
    apply hspin.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
    linear_combination (Gon.spin 42 - 1) * e
  have hvw := sub_ne_zero.mpr (hsep hj hi hij.symm hw hv)
  have huv := sub_ne_zero.mpr (hsep hl hi hil.symm hu hv)
  have huw := sub_ne_zero.mpr (hsep hl hj hjl.symm hu hw)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn hz) hvw) huv) huw
  linear_combination h

theorem side_neighbors (hnt : ¬P.touching C) (hi : i ∈ P.L) :
    ∃ k ∈ P.T, ∃ l ∈ P.T, k ≠ l ∧
      C.index (F.next (P.v i) k) = C.index (P.v i) + 1 ∧
      C.index (P.v i) = C.index (F.next (P.v i) l) + 1 := by
  let x := P.v i
  let y := C.index.symm (C.index x + 1)
  let z := C.index.symm (C.index x - 1)
  have hy : C.index y = C.index x + 1 := C.index.apply_symm_apply _
  have hz : C.index x = C.index z + 1 := by
    unfold z
    rw [C.index.apply_symm_apply,sub_add_cancel]
  obtain ⟨k,hk,h1⟩ := P.exterior_step F hi (C.step F hy) (by
    intro a ha e
    exact hnt ⟨i,hi,a,ha,e ▸ hy⟩)
  have hzx := C.step F hz
  obtain ⟨l,hl,h2⟩ := P.exterior_step F hi (hzx.reverse
    ((F.full.card _).trans (F.full.card _).symm)) (by
    intro a ha e
    exact hnt ⟨a,ha,i,hi,e ▸ hz⟩)
  refine ⟨k,hk,l,hl,?_,by rw [h1]; exact hy,by rw [h2]; exact hz⟩
  intro e
  have hp : y = z := h1.symm.trans ((congrArg (F.next (P.v i)) e).trans h2)
  rw [← hp,hy] at hz
  exact (show ∀ q : Fin 42, q ≠ q + 1 + 1 by decide) _ hz

include M F in
theorem split_size (hnt : ¬P.touching C) : P.L.card = 3 := by
  have ht := P.transverse_two M F.full F.labels
  have hT : P.T.card = 6 - P.L.card := by
    rw [T,card_sdiff_of_subset P.subset,P.big,F.full.dim]
  have h3 := P.three
  by_contra hne
  have htwo : P.T.card = 2 := by omega
  obtain ⟨k,hk⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ht)
  obtain ⟨S,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset P.L)
    (by simp : (∅ : Finset I).card ≤ 3) h3
  obtain ⟨a,c,d,hac,had,hcd,rfl⟩ := card_eq_three.mp hc
  refine P.not_all_sides M F C (hs (mem_insert_self a _))
    (hs (mem_insert_of_mem (mem_insert_self c _))) (hs (by simp : d ∈ ({a,c,d} : Finset I)))
    hk hac had hcd ?_
  intro r hr
  obtain ⟨l,hl,m,hm,hne',h1,h2⟩ := P.side_neighbors F C hnt hr
  have he : ({l,m} : Finset I) = P.T :=
    eq_of_subset_of_card_le (insert_subset hl (singleton_subset_iff.mpr hm))
      (by rw [htwo]; simp [hne'])
  rw [← he,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact Or.inl h1
  exact Or.inr h2

include M in
theorem gap_over (hnt : ¬P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (h0 : C.num (P.v i) = 0) (h1 : 0 < C.num (P.v j)) (h2 : C.num (P.v j) < C.num (P.v l))
    (hk : k ∈ P.T)
    (hw : C.num (F.next (P.v i) k) < C.num (P.v j))
    {z : Points W b} (hz : P.T.erase k ⊆ active z.val)
    (hzl : z ≠ P.v l) :
    C.num z ≤ C.num (P.v j) := by
  have hij : i ≠ j := fun e => by rw [← e,h0] at h1; omega
  have hil : i ≠ l := fun e => by rw [← e,h0] at h2; omega
  have hjl : j ≠ l := fun e => by rw [e] at h2; omega
  have hall : ({i,j,l} : Finset I) = P.L := eq_of_subset_of_card_le
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl))) (by
      rw [P.split_size M F C hnt,show ({i,j,l} : Finset I).card = 3 from
        card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩])
  have hs (a : I) (ha : a ∈ P.L) : a = i ∨ a = j ∨ a = l := by
    rw [← hall,mem_insert,mem_insert,mem_singleton] at ha
    exact ha
  have first : C.num (P.v i) < C.num (F.next (P.v i) k) := by
    have := C.num_inj.ne (P.outside_center F hi hk hi)
    omega
  have gap (a : I) (ha : a ∈ P.L) : ¬(C.index (P.v i) < C.index (P.v a) ∧
      C.index (P.v a) < C.index (P.v j)) := by
    rcases hs a ha with rfl|rfl|rfl <;> unfold Wheel.num at * <;> omega
  have hs' : P.T.erase k ⊆ active (F.next (P.v i) k).val := by
    intro a ha
    exact F.keeps (P.trans_active hi hk) (P.trans_active hi (mem_erase.mp ha).2)
      (mem_erase.mp ha).1
  have hI : C.index (P.v i) < C.index (P.v j) := by unfold Wheel.num at *; omega
  have hu := (P.in_gap F C hi hj hk hI gap hs' first hw).2.2.2
  by_contra! h
  have hn := C.num_inj.ne hzl
  rcases lt_or_gt_of_ne hn with hh|hh
  · have gap' (a : I) (ha : a ∈ P.L) : ¬(C.index (P.v j) < C.index (P.v a) ∧
        C.index (P.v a) < C.index (P.v l)) := by
      rcases hs a ha with rfl|rfl|rfl <;> unfold Wheel.num at * <;> omega
    exact (P.in_gap F C hj hl hk h2 gap' hz h hh).1.not_ge hu.le
  obtain ⟨f,he,hu',hd⟩ := C.secant (lt_trans hI (show C.index (P.v j) < C.index (P.v l) from h2))
  have hm : ∀ a ∈ P.L, (-f) (P.v a).val ≤ (-f) (P.v i).val := by
    intro a ha
    simp only [LinearMap.neg_apply,neg_le_neg_iff]
    rcases hs a ha with rfl|rfl|rfl
    · exact le_rfl
    · exact (hu' _ hI h2).le
    exact he.le
  have hv := P.better_step F hi hk hz (-f) hm (neg_lt_neg (hd z (Or.inr hh)))
  exact (hu' _ first (lt_trans (show C.index (F.next (P.v i) k) < C.index (P.v j) from hw)
    (show C.index (P.v j) < C.index (P.v l) from h2))).not_ge (neg_lt_neg_iff.mp hv).le

end Packet

end RankCompetition.NR01.Odd.Slice
