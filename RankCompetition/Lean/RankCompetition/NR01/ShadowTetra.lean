module

public import RankCompetition.NR01.ShadowTight
public import RankCompetition.NR01.ShadowFortyOne

/-!
# Excluding tetrahedral packets at order 42
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

variable (C : Wheel W b)

include M in
theorem fixed_when_reversed (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hv : C.index (P.v j) = C.index (P.v i) + 1)
    (hw : C.index (F.next (P.v i) k) = C.index (F.next (P.v j) k) + 1) :
    ∀ r ∈ P.L, P.factor F r k = 1 := by
  have h0 : 0 < 42 := by decide
  have h3 : 3 ≤ 42 := by decide
  have root (x : Points W b) : C.proj x.val ^ 42 = 1 := by rw [C.law,Gon.is_root]
  obtain ⟨t,ht,h',h''⟩ := P.proportional M F hi hj hk
  have hproj := congrArg (C.picture F M).proj h'
  rw [P.offset_image,map_smul,P.offset_image] at hproj
  have heq := Gon.chord_relation h0 (root (P.v i)) (root (P.v j))
    (root (F.next (P.v i) k)) (root (F.next (P.v j) k)) ht h'' hproj
  have swap (u v : ℂ) : Gon.score u v = Gon.score v u := by
    simp [Gon.score,mul_comm]
  rw [swap (C.proj (F.next (P.v j) k).val),C.spin_iff.mpr hv,
    C.spin_iff.mpr hw,Gon.side_score h0 (root _),Gon.side_score h0 (root _)] at heq
  have hp : P.factor F i k * P.factor F j k = 1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr (Gon.step_lt h3).ne')
      (by rw [one_mul]; exact heq.symm)
  have hai := P.expansion (C.picture F M) F h3 (C.marked F M P)
    ((P.touching_iff M F C).mpr ⟨i,hi,j,hj,hv⟩) hi hk
  have haj := P.expansion (C.picture F M) F h3 (C.marked F M P)
    ((P.touching_iff M F C).mpr ⟨i,hi,j,hj,hv⟩) hj hk
  have hfix : P.factor F i k = 1 := by nlinarith
  intro r hr
  obtain ⟨s,_,_,he⟩ := P.proportional M F hi hr hk
  rw [hfix,sub_self,mul_zero] at he
  exact (sub_eq_zero.mp he).symm

include M in
theorem first_four (h : P.positions C = range 4) (ha : i ∈ P.L)
    (hd : j ∈ P.L) (e0 : C.num (P.v i) = 0) (e3 : C.num (P.v j) = 3) :
    ∃ k ∈ P.T, (∀ r ∈ P.L, P.factor F r k = 1) ∧
      C.num (F.next (P.v i) k) = 41 ∧ C.num (F.next (P.v j) k) = 38 := by
  have h1 : 1 ∈ P.positions C := by rw [h]; decide
  have h2 : 2 ∈ P.positions C := by rw [h]; decide
  obtain ⟨a,hA,e1⟩ := (P.mem_positions C).mp h1
  obtain ⟨b',hB,e2⟩ := (P.mem_positions C).mp h2
  obtain ⟨k,hk,e⟩ := P.from_zero F C e0 ha (by rw [h]; decide)
  have out (l : I) (hl : l ∈ P.L) : 4 ≤ C.num (F.next (P.v l) k) := by
    have hn := P.outside_positions F C hl hk
    rw [h,mem_range] at hn
    omega
  have hr := P.reverse_order F C ha hA hk (by omega) (by omega)
  have hs := P.reverse_order F C hA hB hk (by omega) (lt_of_lt_of_le
    (by omega : C.num (P.v b') < 4) (out _ hA))
  have hu := P.reverse_order F C hB hd hk (by omega) (lt_of_lt_of_le
    (by omega : C.num (P.v j) < 4) (out _ hB))
  have ht := P.residue M F C ha hA hB hk
  have ht' := P.residue M F C ha hA hd hk
  rw [e0,e,e1,e2] at ht
  rw [e0,e,e1,e3] at ht'
  rw [e] at hr
  obtain ⟨h40,_,h38⟩ := FortyTwo.four_terminal hr (out _ hd) hu hs ht ht'
  refine ⟨k,hk,P.fixed_when_reversed M F C ha hA hk ?_ ?_,e,h38⟩
  · apply Fin.ext
    rw [Fin.val_add]
    change C.num (P.v a) = (C.num (P.v i) + 1) % 42
    omega
  apply Fin.ext
  rw [Fin.val_add]
  change C.num (F.next (P.v i) k) = (C.num (F.next (P.v a) k) + 1) % 42
  omega

include M F C in
theorem triangles : P.L.card = 3 := by
  have hb := P.transverse_two M F.full F.labels
  have ht : P.T.card = 6 - P.L.card := by
    rw [T,card_sdiff_of_subset P.subset,P.big,F.full.dim]
  have h3 := P.three
  by_contra ne
  have h4 : P.L.card = 4 := by omega
  have htouch : P.touching C := by
    by_contra h
    exact ne (P.split_size M F C h)
  obtain ⟨D,hD⟩ := P.choose_chart M F C htouch
  rw [h4] at hD
  have h0 : 0 ∈ P.positions D := by rw [hD]; decide
  have h3' : 3 ∈ P.positions D := by rw [hD]; decide
  obtain ⟨i,hi,ei⟩ := (P.mem_positions D).mp h0
  obtain ⟨j,hj,ej⟩ := (P.mem_positions D).mp h3'
  let E := (D.shift (D.index (P.v j))).back
  have e (v : Points W b) : E.num v = (3 + 42 - D.num v) % 42 := by
    unfold E
    rw [Wheel.num_back,Wheel.num_shift]
    have := D.bound v
    unfold Wheel.num at *
    omega
  have hE : P.positions E = range 4 := by
    apply eq_of_subset_of_card_le
    · intro t hh
      obtain ⟨r,hr,rfl⟩ := (P.mem_positions E).mp hh
      have hmem : D.num (P.v r) ∈ P.positions D :=
        (P.mem_positions D).mpr ⟨r,hr,rfl⟩
      rw [hD,mem_range] at hmem
      rw [mem_range,e]
      omega
    rw [P.positions_card,card_range,h4]
  obtain ⟨k,hk,hf,_,h38⟩ := P.first_four M F D hD hi hj ei ej
  obtain ⟨l,hl,hg,h41,_⟩ := P.first_four M F E hE hj hi
    (by rw [e]; omega) (by rw [e]; omega)
  have hne : k ≠ l := by
    intro he
    rw [e,← he,h38] at h41
    omega
  have hpair : ({k,l} : Finset I) = P.T :=
    eq_of_subset_of_card_le (insert_subset hk (singleton_subset_iff.mpr hl))
      (by rw [ht,h4]; simp [hne])
  have hu : P.Normalized := by
    refine ⟨fun r => ((P.v r).val r)⁻¹,?_⟩
    intro x
    have hmass := P.interpolate M F hi x
    have hz (r : I) (hr : r ∈ P.T) : P.factor F i r = 1 := by
      rw [← hpair,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact hf _ hi
      exact hg _ hi
    rw [sum_eq_zero (fun r hr => by rw [hz r hr,sub_self,mul_zero] :
      ∀ r ∈ P.T, x.val r / P.offset F i r r * (1 - P.factor F i r) = 0),add_zero] at hmass
    rw [hmass]
    exact sum_congr rfl fun r _ => by rw [div_eq_mul_inv,mul_comm]
  let R := C.picture F M
  have hm := C.marked F M P
  have hor := C.circular F M
  have hr := P.consecutive R F (by decide) hor hm hu
  exact F.no_block (by decide : 0 < 42) hor (z := P.v i) (fun _ _ => mem_univ _)
    P.three (x := P.v i) ⟨P,rfl,hu,fun r h => (hm _ h).1,hr,i,hi,rfl⟩

end Packet

end RankCompetition.NR01.Odd.Slice
