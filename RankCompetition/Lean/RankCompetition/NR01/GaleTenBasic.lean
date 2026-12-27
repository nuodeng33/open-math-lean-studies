module

public import RankCompetition.NR01.GaleTenFour

/-!
# Disjoint triangles and the tetrahedron rule at order forty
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

variable {x y z v : C.Pt} {S : Face}

theorem old_two (hx : x ∈ C.marked) (hy : y ∈ C.marked) (hz : z ∈ C.marked)
    (hxy : Linked x y) (hxz : Linked x z) (hne : y ≠ z)
    (hs : S.card = 3) (hi : S ⊆ active x.val) (hj : S ⊆ active y.val)
    (hk : S ⊆ active z.val) (hv : S ⊆ active v.val) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ C.old v - C.old x =
      a • (C.old y-C.old x) + b • (C.old z-C.old x) := by
  obtain ⟨i,hi₁,hi₂,h₁⟩ := hxy
  obtain ⟨j,hj₁,hj₂,h₂⟩ := hxz
  have hy' := C.pivot_unique hi₁ hi₂ h₁
  have hz' := C.pivot_unique hj₁ hj₂ h₂
  have hir : i ∉ S := fun e => hi₂ (hj e)
  have hjr : j ∉ S := fun e => hj₂ (hk e)
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hy'.trans hz'.symm)
  have heq : active x.val = insert i (insert j S) := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hi₁ (insert_subset hj₁ hi)) ?_
    rw [C.five,card_insert_of_notMem (by simp [hij,hir]),card_insert_of_notMem hjr,hs]
  subst y z
  have hiy := C.step_pos hx hi₁ hy
  have hjz := C.step_pos hx hj₁ hz
  refine ⟨C.old v i / C.old (C.pivot x i) i,C.old v j / C.old (C.pivot x j) j,
    div_nonneg (C.old_nn _ _) hiy.le,div_nonneg (C.old_nn _ _) hjz.le,?_⟩
  apply sub_eq_zero.mp
  apply x.property.2
  · exact C.p.dir.sub_mem (diff_mem (C.feasible _).1 (C.feasible _).1)
      (C.p.dir.add_mem
        (C.p.dir.smul_mem _ (diff_mem (C.feasible _).1 (C.feasible _).1))
        (C.p.dir.smul_mem _ (diff_mem (C.feasible _).1 (C.feasible _).1)))
  intro k hl
  rw [heq,mem_insert,mem_insert] at hl
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases hl with rfl|rfl|hl
  · rw [C.old_zero hi₁,C.old_zero (h₂ _ hi₁ hij)]
    simp [hiy.ne']
  · rw [C.old_zero hj₁,C.old_zero (h₁ _ hj₁ hij.symm)]
    simp [hjz.ne']
  rw [C.old_zero (hi hl),C.old_zero (hj hl),C.old_zero (hk hl),C.old_zero (hv hl)]
  ring

theorem same_half (hx : x ∈ C.marked) (hy : y ∈ C.marked) (hz : z ∈ C.marked)
    (hv : v ∈ C.marked) (hxy : Linked x y) (hxz : Linked x z) (hne : y ≠ z)
    (hs : S.card = 3) (hi : S ⊆ active x.val) (hj : S ⊆ active y.val)
    (hk : S ⊆ active z.val) (hw : S ⊆ active v.val)
    (ha : Around (C.tag x) (C.tag y) (C.tag z))
    (hb : Around (C.tag x) (C.tag v) (C.tag y)) : False := by
  obtain ⟨s,t,_,ht,he⟩ := C.old_two hx hy hz hxy hxz hne hs hi hj hk hw
  have h := congrArg (fun w => areaForm (C.tag x) (C.tag y) (C.p.project w)) he
  simp only [map_sub,map_smul,map_add,smul_eq_mul,C.eq_root hx,C.eq_root hy,
    C.eq_root hz,C.eq_root hv] at h
  have h0 : areaForm (C.tag x) (C.tag y) (root (C.tag y) - root (C.tag x)) = 0 := by
    rw [area_eq]
    unfold orient
    ring
  rw [← map_sub,← map_sub,← map_sub,h0,mul_zero,zero_add] at h
  exact (area_neg C.three hb).not_ge (h.symm ▸ mul_nonneg ht (area_pos C.three ha).le)

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

theorem joined_neighbor (h : C.Ready P) (hc : C.Joined P) (hi : i ∈ P.L) :
    ∃ j ∈ P.L, nextTo (C.src P i) (C.src P j) := by
  by_contra! he
  have step (u : Fin 40) (hu : u ∈ C.indices P) (v : Fin 40) (hv : v ∈ C.indices P)
      (hm : nextTo u v) : (u = C.src P i ↔ v = C.src P i) := by
    constructor
    · rintro rfl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact (he j hj hm).elim
    rintro rfl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact (he j hj (Or.symm hm)).elim
  obtain ⟨j,hj,_,_,hne,_⟩ := C.other_two hi
  exact C.src_ne h hi hj hne ((hc (· = C.src P i) step _ (C.inside hi) _ (C.inside hj)).mp rfl).symm

theorem include_two (h : C.Ready P) (hc : C.Joined P) (ht : P.L.card = 3) (D : Chart)
    (hi : i ∈ P.L) (h₀ : D (C.src P i) = 0)
    (hj : j ∈ P.L) (h₁ : D (C.src P j) = 1)
    (he : ∀ l ∈ P.L, D (C.src P l) ≠ 39) :
    P.L.image (fun u => (D (C.src P u)).val) = range P.L.card := by
  let A := P.L.image (fun i => (D (C.src P i)).val)
  have hsize : A.card = P.L.card :=
    card_image_of_injOn fun _ hi _ hj e => C.src_inj h hi hj (D.inj (Fin.ext e))
  have hx (u : Fin 40) (hu : u ∈ C.indices P) : D u ≠ 39 := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact he l hl
  have h₂ : 2 ∈ A := by
    by_contra hn
    have hcut (u : Fin 40) (hu : u ∈ C.indices P) : (D u).val ≠ 2 := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
      exact fun e => hn (mem_image.mpr ⟨l,hl,e⟩)
    have hh := C.prefix_cut hc D ⟨_,C.inside hi,h₀⟩ hx 2 hcut (by decide)
    have hs : A ⊆ range 2 := by
      intro x hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hh _ (C.inside hl))
    have hle := card_le_card hs
    rw [hsize,ht,card_range] at hle
    contradiction
  refine Eq.symm (eq_of_subset_of_card_le ?_ (by rw [card_range];exact hsize.le))
  intro x hx
  rw [ht,mem_range] at hx
  interval_cases x
  · exact mem_image.mpr ⟨i,hi,by rw [h₀];rfl⟩
  · exact mem_image.mpr ⟨j,hj,by rw [h₁];rfl⟩
  exact h₂

theorem terminal_transfer (h : C.Ready P) (hc : C.Clean P) (ht : P.L.card = 3) (D : Chart)
    (hi : i ∈ P.L) (h₀ : D (C.src P i) = 0)
    (hj : j ∈ P.L) (h₁ : D (C.src P j) = 1) (hk : k ∈ P.T)
    (h₃ : D (C.dst P i k) = 39) :
    21 ≤ (D (C.dst P j k)).val ∧ (D (C.dst P j k)).val < 39 := by
  have hf := C.outside h hi hk (hc _ hk _ hi)
  have he (l : Label) (hl : l ∈ P.L) : D (C.src P l) ≠ 39 :=
    fun e => hf (mem_image.mpr ⟨l,hl,D.inj (e.trans h₃.symm)⟩)
  have hs := C.include_two h (C.clean_joined h hc ht) ht D hi h₀ hj h₁ he
  have hm : 2 ∈ range P.L.card := mem_range.mpr (by omega)
  rw [← hs] at hm
  obtain ⟨l,hl,h₂⟩ := mem_image.mp hm
  have hbound := C.outside_chart h D hs hl hk (hc _ hk _ hl)
  have hlt := C.fall h D hs hi hj hk (hc _ hk) (by rw [h₀,h₁];decide)
  have hgt := C.fall h D hs hj hl hk (hc _ hk) (by rw [h₁,h₂];decide)
  have hd := C.testDst h D hi hj hl hk (hc _ hk)
  rw [h₀,h₁,h₂,h₃] at hd
  rw [h₃] at hlt
  change (D (C.dst P j k)).val < 39 at hlt
  have := Forty.terminal hlt (ht ▸ hbound) hgt hd
  omega

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

variable {Q : C.Cell}

theorem two_determine (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : j ≠ i) :
    P.U = active (P.v i).val ∪ active (P.v j).val := by
  ext t
  rw [P.act _ hi,P.act _ hj,mem_union,packet_erase,packet_erase]
  by_cases e : t = i
  · subst t
    simp [hne.symm]
  tauto

theorem distinct_forks (hi : i ∈ P.L) (hj : j ∈ P.L) (hr : r ∈ Q.L) (hl : l ∈ Q.L)
    (hne : j ≠ i) (hne' : l ≠ r) (hu : P.U ≠ Q.U) (he : P.v i = Q.v r) :
    P.v j ≠ Q.v l := by
  intro eq
  exact hu (by rw [C.two_determine hi hj hne,C.two_determine hr hl hne',he,eq])

theorem other_direction (hi : i ∈ P.L) (hr : r ∈ Q.L) (hl : l ∈ Q.L)
    (hne : l ≠ r) (hu : P.U ≠ Q.U) (he : P.v i = Q.v r) :
    l ∈ P.T ∧ C.out P i l = Q.v l := by
  have hm : l ∈ active (P.v i).val := by
    rw [he]
    exact mem_active.mpr (Q.v_zero hr (Q.subset hl) hne)
  rw [P.act _ hi,packet_erase] at hm
  have hv : C.out P i l = Q.v l := by rw [out,he,C.same_cell hr hl hne]
  refine ⟨packet_T.mpr ⟨hm.2,?_⟩,hv⟩
  intro ht
  exact C.distinct_forks hi ht hr hl hm.1 hne hu he ((C.same_cell hi ht hm.1).symm.trans hv)

theorem forward_forks (h : C.Ready P) (g : C.Ready Q) (hc : C.Clean P) (gc : C.Clean Q)
    (ht : P.L.card = 3) (gt : Q.L.card = 3) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hr : r ∈ Q.L) (hl : l ∈ Q.L) (hu : P.U ≠ Q.U) (he : P.v i = Q.v r)
    (ha : C.src P j = C.src P i + 1) (hb : C.src Q r = C.src Q l + 1) : False := by
  have hi' : C.src P i = C.src Q r := congrArg C.tag he
  have hji : j ≠ i := by
    rintro rfl
    exact (Cubic.cyclic_step C.three (C.src P j)).1 ha
  have hlr : l ≠ r := by
    rintro rfl
    exact (Cubic.cyclic_step C.three (C.src Q l)).1 hb
  obtain ⟨h₁,e₁⟩ := C.other_direction hi hr hl hlr hu he
  obtain ⟨h₂,e₂⟩ := C.other_direction hr hi hj hji hu.symm he.symm
  let D : Chart := ⟨C.src P i,false⟩
  let E : Chart := ⟨C.src P i,true⟩
  have f (x : Fin 40) : D x = x-C.src P i := rfl
  have b (x : Fin 40) : E x = C.src P i-x := rfl
  have h₀ : D (C.src P i) = 0 := D.zero
  have g₀ : E (C.src Q r) = 0 := by rw [← hi'];exact E.zero
  have h₁' : D (C.src P j) = 1 := by rw [f,ha];abel
  have g₁' : E (C.src Q l) = 1 := by rw [b,hi',hb];abel
  have h₃ : D (C.src Q l) = 39 := by
    rw [f,hi',hb,show C.src Q l-(C.src Q l+1) = -(1:Fin 40) by abel]
    decide
  have g₃ : E (C.src P j) = 39 := by
    rw [b,ha,show C.src P i-(C.src P i+1) = -(1:Fin 40) by abel]
    decide
  have ht' := C.terminal_transfer h hc ht D hi h₀ hj h₁' h₁ (by rw [dst,e₁];exact h₃)
  have gt' := C.terminal_transfer g gc gt E hr g₀ hl g₁' h₂ (by rw [dst,e₂];exact g₃)
  have inv (x : Fin 40) : E x = -(D x) := by rw [b,f,neg_sub]
  rw [inv,Fin.val_neg'] at gt'
  obtain ⟨S,hs,hs₁,hs₂,hs₃,hs₄⟩ := C.common_three hi hj hji.symm h₁
  rw [e₁] at hs₃
  have hsw : S ⊆ active (C.out Q l j).val := by
    intro t ht
    refine C.keep (C.initial hl h₂) (hs₃ ht) ?_
    intro e
    subst t
    exact (P.v_pos hj).ne' (mem_active.mp (hs₂ ht))
  apply C.same_half (h _ hj).1 (hc l h₁ j hj) (h _ hi).1 (gc j h₂ l hl)
    (C.edge (C.initial hj h₁))
    (by rw [← C.same_cell hj hi hji.symm]
        exact C.edge (mem_active.mpr (P.v_zero hj (P.subset hi) hji.symm)))
    (C.out_ne hj hi h₁) hs hs₂ hs₄ hs₁ hsw
  · change Around (C.src P j) (C.dst P j l) (C.src P i)
    have eq := D.orientation (C.src P j) (C.dst P j l) (C.src P i)
    refine eq.mp ?_
    rw [h₁',h₀]
    unfold Around
    have : (1:Fin 40).val = 1 := rfl
    omega
  change Around (C.src P j) (C.dst Q l j) (C.dst P j l)
  have eq := D.orientation (C.src P j) (C.dst Q l j) (C.dst P j l)
  refine eq.mp ?_
  rw [h₁']
  have hge : 2 ≤ (D (C.dst Q l j)).val ∧ (D (C.dst Q l j)).val ≤ 19 := by omega
  unfold Around
  have : (1:Fin 40).val = 1 := rfl
  omega

theorem no_overlap (h : C.Ready P) (g : C.Ready Q) (hc : C.Clean P) (gc : C.Clean Q)
    (ht : P.L.card = 3) (gt : Q.L.card = 3) (hi : i ∈ P.L) (hr : r ∈ Q.L)
    (hu : P.U ≠ Q.U) (he : P.v i = Q.v r) : False := by
  obtain ⟨j,hj,ha⟩ := C.joined_neighbor h (C.clean_joined h hc ht) hi
  obtain ⟨l,hl,hb⟩ := C.joined_neighbor g (C.clean_joined g gc gt) hr
  have hj' := (C.side_ends ha).choose_spec.2.2.1
  have hl' := (C.side_ends hb).choose_spec.2.2.1
  have hne := C.distinct_forks hi hj hr hl (fun e => hj' (congrArg (C.src P) e.symm))
    (fun e => hl' (congrArg (C.src Q) e.symm)) hu he
  have neq : C.src P j ≠ C.src Q l :=
    fun eq => hne (C.tag_inj (h _ hj).1 (g _ hl).1 eq)
  have eg : C.src P i = C.src Q r := congrArg C.tag he
  rcases ha with a|a <;> rcases hb with b|b
  · exact neq (by rw [a,b,eg])
  · exact C.forward_forks h g hc gc ht gt hi hj hr hl hu he a b
  · exact C.forward_forks g h gc hc gt ht hr hl hi hj hu.symm he.symm b a
  exact neq (add_right_cancel (a.symm.trans (eg.trans b)))

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

variable (π : Equiv.Perm Label)

theorem apart_clean {U V : Face} (hu : U.card = 6) (hv : V.card = 6) (hne : U ≠ V)
    (hb : (block (C.family π) U).card = 3) (hc : (block (C.family π) V).card = 3)
    (hd : Disjoint (C.hidden π) (near (C.family π) U))
    (he : Disjoint (C.hidden π) (near (C.family π) V)) :
    Disjoint (block (C.family π) U) (block (C.family π) V) := by
  obtain ⟨P,rfl⟩ := C.to_cell π hu hb.ge
  obtain ⟨Q,rfl⟩ := C.to_cell π hv hc.ge
  rw [C.pack_card] at hb hc
  obtain ⟨h₁,h₂⟩ := C.ready_of_empty π hd
  obtain ⟨h₃,h₄⟩ := C.ready_of_empty π he
  rw [disjoint_left]
  intro X hx hy
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  obtain ⟨j,hj,hx⟩ := (C.member_iff π).mp hy
  have hn : P.U ≠ Q.U := fun e => hne (congrArg (fun S : Face => S.image π) e)
  exact C.no_overlap h₁ h₃ h₂ h₄ hb hc hi hj hn (C.mask_inj π hx.symm)

theorem basic (hl : C.Large) : Basic40 (C.family π) (C.hidden π) :=
  ⟨C.rules π (fun _ h _ hi hf ht => C.fortieth_tetra h hi hf ht hl),
    fun _ _ => C.apart_clean π⟩

theorem basic40 (hlarge : ∀ a : Label, 12 ≤ (univ.filter fun x : C.Pt => a ∈ active x.val).card) :
    ∃ H : Family, Basic40 (univ.image fun x : C.Pt => (active x.val).image π) H :=
  ⟨C.hidden π,C.basic π hlarge⟩

end Scene

end RankCompetition.NR01.Odd.Ten
