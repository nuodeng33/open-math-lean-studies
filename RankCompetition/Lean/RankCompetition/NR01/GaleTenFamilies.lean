module

public import RankCompetition.NR01.GaleTenChords
public import RankCompetition.NR01.GaleTenRules

/-!
# Marked triangles as tests on families of active sets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

variable (π : Equiv.Perm Label) {U X Y Z : Face}

def mask (x : C.Pt) : Face := (active x.val).image π

def family : Family := univ.image (C.mask π)

def hidden : Family := (C.markedᶜ).image (C.mask π)

theorem mem_mask (x : C.Pt) (k : Label) : π k ∈ C.mask π x ↔ k ∈ active x.val :=
  π.injective.mem_finset_image

theorem mask_inj : Function.Injective (C.mask π) := by
  intro x y e
  apply active_injective _ _
  ext i
  rw [← C.mem_mask π,← C.mem_mask π,e]

theorem mask_mem (x : C.Pt) : C.mask π x ∈ C.family π :=
  mem_image_of_mem _ (mem_univ _)

theorem unmask (hx : X ∈ C.family π) : ∃ x : C.Pt, C.mask π x = X := by
  obtain ⟨x,_,he⟩ := mem_image.mp hx
  exact ⟨x,he⟩

theorem family_size : (C.family π).card = Fintype.card C.Pt := by
  rw [family,card_image_of_injective _ (C.mask_inj π),card_univ]

theorem hidden_sub : C.hidden π ⊆ C.family π :=
  image_mono (C.mask π) (subset_univ _)

theorem hidden_size : (C.hidden π).card + n = (C.family π).card := by
  rw [hidden,card_image_of_injective _ (C.mask_inj π),C.family_size,card_compl,
    C.mark_card,Nat.sub_add_cancel C.enough]

theorem mem_hidden (x : C.Pt) : C.mask π x ∈ C.hidden π ↔ x ∉ C.marked := by
  rw [hidden,(C.mask_inj π).mem_finset_image,mem_compl]

theorem adj_iff (x y : C.Pt) : adj (C.mask π x) (C.mask π y) ↔ Linked x y := by
  have he : C.mask π x ∩ C.mask π y = (active x.val ∩ active y.val).image π := by
    ext k
    obtain ⟨i,rfl⟩ := π.surjective k
    rw [mem_inter,C.mem_mask,C.mem_mask,π.injective.mem_finset_image,mem_inter]
  rw [adj,he,card_image_of_injective _ π.injective]
  constructor
  · intro h
    refine C.linked_inter ?_ h.ge
    rintro rfl
    rw [inter_self,C.five] at h
    contradiction
  rintro ⟨i,hi,hu,hk⟩
  have he' : active x.val ∩ active y.val = (active x.val).erase i := by
    refine Subset.antisymm ?_ (subset_inter (erase_subset _ _)
      fun j hj => hk _ (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    intro j hj
    obtain ⟨hx,hy⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun e => hu (e ▸ hy),hx⟩
  have := card_erase_add_one hi
  rw [he']
  have := C.five x
  omega

theorem arrow_iff (x y : C.Pt) (k : Label) :
    arrow (C.mask π x) (π k) (C.mask π y) ↔ k ∈ active x.val ∧ y = C.pivot x k := by
  rw [arrow,C.mem_mask,C.mem_mask]
  constructor
  · rintro ⟨hk,hy,hs⟩
    exact ⟨hk,C.pivot_unique hk hy fun j hj hne => (C.mem_mask π _ _).mp
      (hs (mem_erase.mpr ⟨π.injective.ne hne,(C.mem_mask π _ _).mpr hj⟩))⟩
  rintro ⟨hk,rfl⟩
  refine ⟨hk,C.omit_label hk,?_⟩
  intro l hl
  obtain ⟨j,rfl⟩ := π.surjective l
  rw [mem_erase,C.mem_mask] at hl
  exact (C.mem_mask π _ _).mpr (C.keep hk hl.2 (fun e => hl.1 (congrArg π e)))

theorem singular_iff (x : C.Pt) :
    singular (C.hidden π) (C.mask π x) ↔ 2 ≤ (C.lost x).card := by
  have he : (C.hidden π).filter (adj (C.mask π x)) = (C.lost x).image (C.mask π) := by
    ext Y
    constructor
    · intro hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      obtain ⟨y,rfl⟩ := C.unmask π (C.hidden_sub π h₁)
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_neighbors.mpr ((C.adj_iff π _ _).mp h₂),
        (C.mem_hidden π y).mp h₁⟩,rfl⟩
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(C.mem_hidden π y).mpr (mem_sdiff.mp hy).2,
      (C.adj_iff π x y).mpr (mem_neighbors.mp (mem_sdiff.mp hy).1)⟩
  rw [singular,he,card_image_of_injective _ (C.mask_inj π)]

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

variable (π : Equiv.Perm Label) {U X Y Z : Face}

def setOfCell (P : C.Cell) : Face := P.U.image π

theorem mem_set (r : Label) : π r ∈ C.setOfCell π P ↔ r ∈ P.U :=
  π.injective.mem_finset_image

theorem subset_image (B : Face) :
    C.mask π x ⊆ B.image π ↔ active x.val ⊆ B := by
  constructor
  · intro he k hk
    exact (π.injective.mem_finset_image).mp (he ((C.mem_mask π x k).mpr hk))
  exact fun he => image_mono π he

theorem pack_eq (P : C.Cell) :
    block (C.family π) (C.setOfCell π P) = P.L.image (fun i => C.mask π (P.v i)) := by
  ext X
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨x,rfl⟩ := C.unmask π h₁
    have hsub := (C.subset_image π P.U).mp h₂
    have hu : P.U.card = 6 := by rw [P.big,C.dim]
    obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (active x.val).card < P.U.card by rw [C.five,hu];decide)
    have he : active x.val = P.U.erase k := by
      apply eq_of_subset_of_card_le
      · exact fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),hsub hj⟩
      have := card_erase_add_one hk
      rw [C.five]
      omega
    have hp : k ∈ P.L := by
      by_contra e
      apply P.full k (packet_T.mpr ⟨hk,e⟩) x
      exact fun j hj => he.symm ▸ mem_erase.mpr (packet_erase.mp hj)
    have eq : P.v k = x := by
      apply active_injective _ _
      ext j
      change j ∈ active (P.v k).val ↔ j ∈ active x.val
      rw [P.act k hp,packet_erase,he,mem_erase]
    exact mem_image.mpr ⟨k,hp,congrArg (C.mask π) eq⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine mem_filter.mpr ⟨C.mask_mem π _,(C.subset_image π P.U).mpr ?_⟩
  rw [P.act _ hi]
  exact fun _ hj => (packet_erase.mp hj).2

theorem pack_card (P : C.Cell) : (block (C.family π) (C.setOfCell π P)).card = P.L.card := by
  rw [C.pack_eq,card_image_of_injOn]
  intro i hi j hj he
  by_contra h
  exact C.source_ne hi hj h (C.mask_inj π he)

theorem to_cell (hu : U.card = 6) (ht : 3 ≤ (block (C.family π) U).card) :
    ∃ P : C.Cell, C.setOfCell π P = U := by
  let B := U.image π.symm
  have he : B.image π = U := by
    ext i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [π.injective.mem_finset_image]
    change j ∈ U.image π.symm ↔ π j ∈ U
    rw [mem_image]
    exact ⟨fun ⟨k,hk,e⟩ => (by rw [← e,π.apply_symm_apply];exact hk),
      fun h => ⟨π j,h,π.symm_apply_apply _⟩⟩
  have hb : B.card = 6 := (card_image_of_injective _ π.symm.injective).trans hu
  let L := B.filter (fun i => ∃ x : C.Pt, active x.val = B.erase i)
  have hs : L ⊆ B := filter_subset _ _
  have hl : 3 ≤ L.card := by
    have sub : block (C.family π) U ⊆ L.image (fun i => (B.erase i).image π) := by
      intro X hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨x,rfl⟩ := C.unmask π h₁
      rw [← he,C.subset_image] at h₂
      obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show (active x.val).card < B.card by rw [C.five,hb];decide)
      have eq : active x.val = B.erase k := by
        apply eq_of_subset_of_card_le
        · exact fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),h₂ hj⟩
        have := card_erase_add_one hk
        rw [C.five]
        omega
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,x,eq⟩,congrArg (·.image π) eq.symm⟩
    exact ht.trans ((card_le_card sub).trans card_image_le)
  have exists_v (i : Label) : ∃ x : C.Pt, i ∈ L → active x.val = B.erase i := by
    by_cases h : i ∈ L
    · obtain ⟨x,hx⟩ := (mem_filter.mp h).2
      exact ⟨x,fun _ => hx⟩
    exact ⟨C.mark 0,fun hi => (h hi).elim⟩
  choose v hv using exists_v
  have hf : ∀ i ∈ B, i ∉ L → ∀ x : C.Pt, ¬ B.erase i ⊆ active x.val := by
    intro i hi h x hsub
    apply h
    refine mem_filter.mpr ⟨hi,x,Eq.symm (eq_of_subset_of_card_le hsub ?_)⟩
    have := card_erase_add_one hi
    rw [C.five]
    omega
  refine ⟨⟨B,L,by rw [C.dim,hb],hs,hl,v,?_,?_⟩,he⟩
  · intro i hi
    ext j
    rw [hv i hi,mem_erase,packet_erase]
  intro i hi x h
  have h₀ : i ∈ B ∧ i ∉ L := by
    have aux {I : Type} {A B : Finset I} {k : I} :
        k ∈ A \ B ↔ k ∈ A ∧ k ∉ B := mem_sdiff
    exact aux.mp hi
  exact hf i h₀.1 h₀.2 x (fun j hj => h (packet_erase.mpr (mem_erase.mp hj)))

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

variable (π : Equiv.Perm Label) {U X Y Z : Face}

theorem member (hi : i ∈ P.L) :
    C.mask π (P.v i) ∈ block (C.family π) (C.setOfCell π P) := by
  rw [C.pack_eq]
  exact mem_image_of_mem _ hi

theorem member_iff :
    X ∈ block (C.family π) (C.setOfCell π P) ↔ ∃ i ∈ P.L, C.mask π (P.v i) = X := by
  rw [C.pack_eq,mem_image]

theorem common (k : Label) :
    π k ∈ transverse (C.family π) (C.setOfCell π P) ↔ k ∈ P.T := by
  rw [transverse,mem_filter,C.mem_set,packet_T]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro hk
    have he := (C.mem_mask π _ _).mp (h.2 _ (C.member π hk))
    rw [P.act _ hk] at he
    exact (packet_erase.mp he).1 rfl
  intro X hx
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  exact (C.mem_mask π _ _).mpr (C.initial hi (packet_T.mpr h))

theorem near_of_link (hi : i ∈ P.L) (he : Linked (P.v i) x) :
    C.mask π x ∈ near (C.family π) (C.setOfCell π P) :=
  mem_filter.mpr ⟨C.mask_mem π _,_,C.member π hi,(C.adj_iff π _ _).mpr he⟩

theorem out_near (hi : i ∈ P.L) (hk : k ∈ P.T) :
    C.mask π (C.out P i k) ∈ near (C.family π) (C.setOfCell π P) :=
  C.near_of_link π hi (C.edge (C.initial hi hk))

theorem center_near (hi : i ∈ P.L) :
    C.mask π (P.v i) ∈ near (C.family π) (C.setOfCell π P) := by
  obtain ⟨j,hj,_,_,hne,_⟩ := C.other_two hi
  apply C.near_of_link π hj
  rw [← C.same_cell hj hi hne]
  exact C.edge (mem_active.mpr (P.v_zero hj (P.subset hi) hne))

theorem near_lost (hi : i ∈ P.L) :
    (C.lost (P.v i)).image (C.mask π) ⊆ C.hidden π ∩ near (C.family π) (C.setOfCell π P) := by
  intro X hx
  obtain ⟨x,hl,rfl⟩ := mem_image.mp hx
  exact mem_inter.mpr ⟨(C.mem_hidden π _).mpr (mem_sdiff.mp hl).2,
    C.near_of_link π hi (mem_neighbors.mp (mem_sdiff.mp hl).1)⟩

theorem ready_of_empty (h : Disjoint (C.hidden π) (near (C.family π) (C.setOfCell π P))) :
    C.Ready P ∧ C.Clean P := by
  have marked (x : C.Pt) (hx : C.mask π x ∈ near (C.family π) (C.setOfCell π P)) :
      x ∈ C.marked := by
    by_contra he
    exact disjoint_left.mp h ((C.mem_hidden π _).mpr he) hx
  refine ⟨?_,fun k hk i hi => marked _ (C.out_near π hi hk)⟩
  intro i hi
  have hm := marked _ (C.center_near π hi)
  have hv (x : C.Pt) (hx : Linked (P.v i) x) := marked _ (C.near_of_link π hi hx)
  refine ⟨hm,C.live_stable C.live hm (fun _ hk => hv _ (C.edge hk)),?_⟩
  have he : C.lost (P.v i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact (mem_sdiff.mp hy).2 (hv _ (mem_neighbors.mp (mem_sdiff.mp hy).1))
  rw [he,card_empty]
  decide

theorem ready_of_one (hp : C.Pairs)
    (hd : Disjoint (C.hidden π) (block (C.family π) (C.setOfCell π P)))
    (hs : (C.hidden π ∩ near (C.family π) (C.setOfCell π P)).card ≤ 1) : C.Ready P := by
  intro i hi
  have hm : P.v i ∈ C.marked := by
    by_contra he
    exact disjoint_left.mp hd ((C.mem_hidden π _).mpr he) (C.member π hi)
  have hl := (card_le_card (C.near_lost π hi)).trans hs
  rw [card_image_of_injective _ (C.mask_inj π)] at hl
  exact ⟨hm,C.stable_of_one hp hm hl,hl⟩

theorem central (h : C.Ready P) (hi : i ∈ P.L) (hx : x ∉ C.marked)
    (hl : Linked (P.v i) x) : ∃ k ∈ P.T, x = C.out P i k := by
  obtain ⟨k,hk,hu,hv⟩ := hl
  have he := C.pivot_unique hk hu hv
  rw [P.act _ hi] at hk
  obtain ⟨hne,hk⟩ := packet_erase.mp hk
  refine ⟨k,packet_T.mpr ⟨hk,?_⟩,he⟩
  intro hc
  rw [he,C.same_cell hi hc hne] at hx
  exact hx (h _ hc).1

theorem single_loss (h : C.Ready P) (hi : i ∈ P.L) (hx : x ∉ C.marked)
    (hl : Linked (P.v i) x)
    (hs : C.hidden π ∩ near (C.family π) (C.setOfCell π P) = {C.mask π x}) :
    C.FullAt P i ∧ ∀ k ∈ P.T, k ∈ active x.val → C.Complete P k := by
  obtain ⟨r,hr,rfl⟩ := C.central h hi hx hl
  have lone {j k : Label} (hj : j ∈ P.L) (hk : k ∈ P.T) (he : C.out P j k ∉ C.marked) :
      j = i ∧ k = r := by
    have hz := mem_inter.mpr ⟨(C.mem_hidden π _).mpr he,C.out_near π hj hk⟩
    rw [hs,mem_singleton] at hz
    exact C.out_inj hj hi hk hr (C.mask_inj π hz)
  constructor
  · exact fun _ hj hne _ hk => by
      by_contra he
      exact hne (lone hj hk he).1.symm
  intro k hk hmem j hj
  by_contra he
  have hm : r ∉ active (C.out P i r).val := C.omit_label (C.initial hi hr)
  exact hm ((lone hj hk he).2 ▸ hmem)

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

variable (π : Equiv.Perm Label) {U X Y Z : Face}

theorem flat_mask
    (he : Linked (C.out P i k) (C.out P j k)) :
    agree (C.family π) (C.mask π (P.v i)) (C.mask π (P.v j)) (π k) := by
  intro R hr S hs h₁ h₂
  obtain ⟨r,rfl⟩ := C.unmask π hr
  obtain ⟨s,rfl⟩ := C.unmask π hs
  obtain rfl := ((C.arrow_iff π _ _ _).mp h₁).2
  obtain rfl := ((C.arrow_iff π _ _ _).mp h₂).2
  exact (C.adj_iff π _ _).mpr he

theorem two_flat (hn : Odd n) (h : C.Ready P) (hc : C.Clean P) (ht : P.L.card = 3) :
    2 ≤ ((transverse (C.family π) (C.setOfCell π P)).filter
      fun k => flat (C.family π) (C.setOfCell π P) k).card := by
  have sub : (P.T.filter (C.Good P)).image π ⊆
      (transverse (C.family π) (C.setOfCell π P)).filter
        fun k => flat (C.family π) (C.setOfCell π P) k := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    obtain ⟨hk,hg⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨(C.common π _).mpr hk,?_⟩
    intro X hx Y hy hne
    obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
    obtain ⟨j,hj,rfl⟩ := (C.member_iff π).mp hy
    have hij : i ≠ j := fun h => hne (congrArg (fun t => C.mask π (P.v t)) h)
    exact C.flat_mask π (C.flat_transfer hn h hc ht hk hg hi hj hij)
  have hle := card_le_card sub
  rw [card_image_of_injective _ π.injective] at hle
  exact (C.good_count hc ht).trans hle

theorem clean_rule (hn : Odd n)
    (hu : U.card = 6) (ht : (block (C.family π) U).card = 3)
    (he : Disjoint (C.hidden π) (near (C.family π) U)) :
    2 ≤ ((transverse (C.family π) U).filter fun k => flat (C.family π) U k).card := by
  obtain ⟨P,rfl⟩ := C.to_cell π hu ht.ge
  obtain ⟨h,hc⟩ := C.ready_of_empty π he
  exact C.two_flat π hn h hc ((C.pack_card π P).symm.trans ht)

theorem partner_mask (hn : Odd n) (h : C.Ready P) (hp : C.Pairs)
    (hi : i ∈ P.L) (hx : x ∉ C.marked) (hl : Linked (P.v i) x)
    (hs : C.hidden π ∩ near (C.family π) (C.setOfCell π P) = {C.mask π x}) :
    ∃ Y ∈ block (C.family π) (C.setOfCell π P), C.mask π (P.v i) ≠ Y ∧
      partner (C.family π) (C.hidden π) (C.setOfCell π P) (C.mask π (P.v i)) Y (C.mask π x) := by
  obtain ⟨hfull,hdir⟩ := C.single_loss π h hi hx hl hs
  obtain ⟨j,hj,hij,hd⟩ := C.side_partner hn h hi hfull
  refine ⟨_,C.member π hj,(C.mask_inj π).ne (C.source_ne hi hj hij),?_⟩
  intro l hl R hr S hs h₁ h₂
  obtain ⟨k,rfl⟩ := π.surjective l
  rw [mem_inter,C.common,C.mem_mask] at hl
  obtain ⟨hk,hk'⟩ := hl
  have hc := hdir k hk hk'
  obtain ⟨r,rfl⟩ := C.unmask π hr
  obtain ⟨s,rfl⟩ := C.unmask π hs
  obtain rfl := ((C.arrow_iff π _ _ _).mp h₁).2
  obtain rfl := ((C.arrow_iff π _ _ _).mp h₂).2
  rw [C.adj_iff,C.singular_iff,C.singular_iff]
  by_cases hv : 2 ≤ (C.lost (C.out P i k)).card
  · exact .inr (.inl hv)
  by_cases hw : 2 ≤ (C.lost (C.out P j k)).card
  · exact .inr (.inr hw)
  exact .inl (C.reflect_side hn h hi hj hij hk hc
    (C.stable_of_one hp (hc _ hi) (by omega)) (C.stable_of_one hp (hc _ hj) (by omega)) hd)

theorem single_rule (hn : Odd n) (hsize : (C.family π).card = 42)
    (hu : U.card = 6) (ht : (block (C.family π) U).card = 3)
    (hd : Disjoint (C.hidden π) (block (C.family π) U))
    (hs : C.hidden π ∩ near (C.family π) U = {Z})
    (hx : X ∈ block (C.family π) U) (hl : adj X Z) :
    ∃ Y ∈ block (C.family π) U, X ≠ Y ∧ partner (C.family π) (C.hidden π) U X Y Z := by
  obtain ⟨P,rfl⟩ := C.to_cell π hu ht.ge
  have hp := C.pairs_of_full ((C.family_size π).symm.trans hsize)
  have h := C.ready_of_one π hp hd (by rw [hs,card_singleton])
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  have hz : Z ∈ C.hidden π := (mem_inter.mp (hs.symm ▸ mem_singleton_self Z :
    Z ∈ C.hidden π ∩ near (C.family π) (C.setOfCell π P))).1
  obtain ⟨z,rfl⟩ := C.unmask π (C.hidden_sub π hz)
  exact C.partner_mask π hn h hp hi ((C.mem_hidden π _).mp hz) ((C.adj_iff π _ _).mp hl) hs

end Scene

end RankCompetition.NR01.Odd.Ten
