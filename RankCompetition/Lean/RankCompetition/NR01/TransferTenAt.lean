module

public import RankCompetition.NR01.TransferTenCells

/-! Support containment, neighborhood size, and the number of
labels on a selected family are read from a single field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

structure At (p : ℕ) (x : Layer) (i : ℕ) (S : Finset Ix) : Prop where
  board : Board p
  bound : i < x.size
  read : get 32 x.word i = code S

variable {p i : ℕ} {S : Finset Ix} {x : Layer} {A : Atom}

lemma ids_nodup : ids.Nodup := List.nodup_range

lemma labels_nodup : labels.Nodup := by decide +kernel

lemma label_spec (j : Fin 9) : code ({j} : Atom) = 2^j.val := by
  rw [show ({j} : Atom) = insert j ∅ by rfl,code_insert,code_empty,Nat.or_zero]

lemma label_mem (j : Fin 9) : code ({j} : Atom) ∈ labels := by
  rw [label_spec]
  exact List.mem_map_of_mem (List.mem_range.mpr j.isLt)

lemma of_label {a : ℕ} (ha : a ∈ labels) : ∃ j : Fin 9, code ({j} : Atom) = a := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact ⟨⟨j,List.mem_range.mp hj⟩,label_spec _⟩

lemma count_image {α : Type*} {l : List ℕ} (hl : l.Nodup) {f : ℕ → ℕ}
    (hf : ∀ k ∈ l, Sparse (f k)) (hs : l.length < 2^32)
    (e : α → ℕ) (he : Function.Injective e) (A : Finset α)
    (h : ∀ k, k ∈ l ∧ onBit (f k) i ↔ ∃ a ∈ A, e a = k) :
    get 32 (plus l f) i = A.card := by
  rw [get_plus hf hs,← List.toFinset_card_of_nodup (hl.filter _)]
  have hh : (l.filter fun k => (f k).testBit (32*i)).toFinset = A.image e := by
    ext k
    rw [List.mem_toFinset,List.mem_filter,mem_image]
    exact h k
  rw [hh,card_image_of_injective _ he]

namespace At
variable (g : At p x i S)

include g in
lemma selected (a : Ix) : onBit (plane x a.val) i ↔ a ∈ S := by
  rw [on_plane g.bound (a.isLt.trans (by decide : 30 < 32)),g.read,test_code]

include g in
lemma observed (A : Atom) :
    onBit (seen (fields p) x (code A)) i ↔ ∃ Y ∈ family p S, A ⊆ Y := by
  rw [seen,on_some]
  constructor
  · rintro ⟨j,hj,he⟩
    let a : Ix := ⟨j,(ids_mem _).mp (List.mem_filter.mp hj).1⟩
    exact ⟨_,mem_image_of_mem _ ((g.selected a).mp he),(faces_iff g.board.small a).mp hj⟩
  rintro ⟨Y,hY,h⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hY
  exact ⟨_,(faces_iff g.board.small a).mpr h,(g.selected a).mpr ha⟩

include g in
lemma neighbor_count (a : Ix) :
    get 32 (degree (fields p) x a.val) i = (near (family p S) (maskCell p a)).card := by
  let K := S.filter (fun j => Adj (maskCell p a) (maskCell p j))
  have he : near (family p S) (maskCell p a) = K.image (maskCell p) := by
    ext T
    rw [mem_near,family,mem_image,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,h⟩
      exact ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,(mem_filter.mp hj).1,rfl⟩,(mem_filter.mp hj).2⟩
  rw [he,card_image_of_injective _ g.board.inj,degree]
  have hl : (around (fields p) a.val).length ≤ 30 :=
    (List.length_filter_le _ _).trans_eq List.length_range
  refine count_image (ids_nodup.filter _) (fun k _ => sparse_plane _ _) (hl.trans_lt (by decide))
    Fin.val Fin.val_injective K ?_
  intro k
  constructor
  · rintro ⟨hk,hh⟩
    obtain ⟨hm,heq⟩ := List.mem_filter.mp hk
    let j : Ix := ⟨k,(ids_mem _).mp hm⟩
    exact ⟨j,mem_filter.mpr ⟨(g.selected j).mp hh,(linked_iff g.board.small a j).mp heq⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨List.mem_filter.mpr ⟨all_ids j,(linked_iff g.board.small a j).mpr (mem_filter.mp hj).2⟩,
    (g.selected j).mpr (mem_filter.mp hj).1⟩

include g in
lemma label_count : get 32 (countLabels (fields p) x) i = (lower (family p S) 1).card := by
  refine count_image labels_nodup (fun k _ => sparse_seen _ _ _) (by decide)
    code code_inj (lower (family p S) 1) ?_
  intro k
  constructor
  · rintro ⟨hk,hh⟩
    obtain ⟨j,rfl⟩ := of_label hk
    exact ⟨_,mem_lower.mpr ⟨card_singleton _,(g.observed _).mp hh⟩,rfl⟩
  rintro ⟨T,hT,rfl⟩
  obtain ⟨ht,hs⟩ := mem_lower.mp hT
  obtain ⟨j,rfl⟩ := card_eq_one.mp ht
  exact ⟨label_mem j,(g.observed _).mpr hs⟩

end At
end RankCompetition.NR01.Odd.Ten.Fast
