module

public import RankCompetition.NR01.TransferTenBranch

/-! The number of removed cells on a four-label set is counted
without assuming the set is present. Empty sets of incident
cells contribute zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i : ℕ} {S : Finset Ix} {x : Layer} {T : Atom}

lemma id_size (s : ℕ → Bool) : (ids.filter s).length ≤ 30 :=
  (List.length_filter_le _ _).trans_eq List.length_range

lemma plus_bound {s : List ℕ} {f : ℕ → ℕ} (h : ∀ k ∈ s, Fast.Sparse (f k))
    (hs : s.length < 2^32) (j : ℕ) : get 32 (plus s f) j ≤ s.length := by
  rw [get_plus h hs]
  exact List.length_filter_le _ _

lemma face_count_bound (p : ℕ) (x : Layer) (d j : ℕ) :
    get 32 (plus (faces p d) (plane x)) j < 32 := by
  have hs : (faces p d).length ≤ 30 := id_size _
  exact (plus_bound (fun k _ => sparse_plane _ _) (hs.trans_lt (by decide)) j).trans_lt
    (hs.trans_lt (by decide))

lemma sparse_rise (x : Layer) (a j k : ℕ) : Fast.Sparse (rise x a j k) :=
  (sparse_bank x.size).and_right _

lemma sparse_rim (p : ℕ) (x : Layer) (d : ℕ) : Fast.Sparse (rimFlag p x d) :=
  (sparse_rise x _ _ _).and_left _

lemma sparse_neg {x : Layer} {v : ℕ} (h : Fast.Sparse v) : Fast.Sparse (neg x v) :=
  (sparse_bank _).xor h

lemma addr_eq (p : ℕ) (S : Finset Ix) (T : Atom) :
    hits (family p S) T = (S.filter (fun j => T ⊆ maskCell p j)).image (maskCell p) := by
  ext U
  rw [mem_hits,family,mem_image,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,h⟩
    exact ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j,(mem_filter.mp hj).1,rfl⟩,(mem_filter.mp hj).2⟩

namespace At
variable (g : At p x i S)

include g in
lemma face_count (T : Atom) :
    get 32 (plus (faces (fields p) (code T)) (plane x)) i = (hits (family p S) T).card := by
  rw [addr_eq p,card_image_of_injective _ g.board.inj]
  have hs : (faces (fields p) (code T)).length ≤ 30 := id_size _
  refine count_image (ids_nodup.filter _) (fun k _ => sparse_plane _ _) (hs.trans_lt (by decide))
    Fin.val Fin.val_injective _ ?_
  intro j
  constructor
  · rintro ⟨hj,hv⟩
    let u : Ix := ⟨j,(ids_mem _).mp (List.mem_filter.mp hj).1⟩
    exact ⟨u,mem_filter.mpr ⟨(g.selected u).mp hv,(faces_iff g.board.small u).mp hj⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨(faces_iff g.board.small j).mpr (mem_filter.mp hj).2,(g.selected j).mpr (mem_filter.mp hj).1⟩

include g in
lemma rim_iff (h : T.card = 4) :
    onBit (rimFlag (fields p) x (code T)) i ↔ T ∈ rim (family p S) := by
  rw [rimFlag,exactly_iff g.bound (by decide) (by decide)
    (fun j _ => face_count_bound _ _ _ j),g.face_count,mem_rim,and_iff_right h]

end At
end RankCompetition.NR01.Odd.Ten.Fast
