module

public import RankCompetition.NR01.TransferTenCountSet

/-! Count how many reconstructed five-element sets contain
a given old label. Boundary contributions are selected by
the single-incidence test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i u : ℕ} {S : Finset Ix} {x : Layer} {T : Atom}

lemma four_code (T : Atom) : code T ∈ four ↔ T.card = 4 := by
  rw [four,List.mem_filter,List.mem_range,and_iff_right (show code T < 512 from code_lt _)]
  exact code_four _

lemma of_four {z : ℕ} (hz : z ∈ four) : ∃ T : Atom, T.card = 4 ∧ code T = z := by
  have hl := List.mem_range.mp (List.mem_filter.mp hz).1
  let T : Atom := univ.filter fun i => z.testBit i.val
  have he : code T = z := by
    apply bits_eq (code_lt _) hl
    intro j hj
    let b : Fin 9 := ⟨j,hj⟩
    change (code T).testBit b.val = z.testBit b.val
    rw [Bool.eq_iff_iff,test_code]
    simp [T]
  exact ⟨T,(four_code T).mp (he.symm ▸ hz),he⟩

lemma four_nodup : four.Nodup := List.nodup_range.filter _

lemma four_size (u : ℕ) : (four.filter (sub u)).length ≤ 512 :=
  (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans_eq List.length_range)

lemma freq_low (p : ℕ) (x : Layer) (u j : ℕ) :
    get 32 (plus (faces p u) (fun i => neg x (plane x i))) j ≤ 30 := by
  have hs : (faces p u).length ≤ 30 := id_size _
  exact (plus_bound (fun _ _ => sparse_neg (sparse_plane _ _)) (hs.trans_lt (by decide)) j).trans hs

lemma freq_high (p : ℕ) (x : Layer) (u j : ℕ) :
    get 32 (plus (four.filter (sub u)) (rimFlag p x)) j ≤ 512 := by
  exact (plus_bound (fun _ _ => sparse_rim p x _) ((four_size u).trans_lt (by decide)) j).trans
    (four_size u)

lemma get_freq (p : ℕ) (x : Layer) (u j : ℕ) :
    get 32 (freq p x u) j = get 32 (plus (faces p u) (fun i => neg x (plane x i))) j +
      get 32 (plus (four.filter (sub u)) (rimFlag p x)) j :=
  get_sum (t:=j+1) (fun k _ => by have := freq_low p x u k;have := freq_high p x u k;omega)
    (by omega)

lemma freq_safe (p : ℕ) (x : Layer) (u j : ℕ) : get 32 (freq p x u) j < 2^10 := by
  rw [get_freq]
  have := freq_low p x u j
  have := freq_high p x u j
  omega

namespace At
variable (g : At p x i S)

include g in
lemma survive (j : Fin 9) :
    get 32 (plus (faces (fields p) (code ({j} : Atom))) (fun t => neg x (plane x t))) i =
      (hits (family p Sᶜ) {j}).card := by
  rw [addr_eq p,card_image_of_injective _ g.board.inj]
  have hs : (faces (fields p) (code ({j} : Atom))).length ≤ 30 := id_size _
  refine count_image (ids_nodup.filter _) (fun _ _ => sparse_neg (sparse_plane _ _))
    (hs.trans_lt (by decide)) Fin.val Fin.val_injective _ ?_
  intro k
  rw [on_neg g.bound]
  constructor
  · rintro ⟨hk,hv⟩
    let a : Ix := ⟨k,(ids_mem _).mp (List.mem_filter.mp hk).1⟩
    exact ⟨a,mem_filter.mpr ⟨mem_compl.mpr (mt (g.selected a).mpr hv),
      (faces_iff g.board.small a).mp hk⟩,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨(faces_iff g.board.small a).mpr (mem_filter.mp ha).2,
    mt (g.selected a).mp (mem_compl.mp (mem_filter.mp ha).1)⟩

include g in
lemma on_rim (j : Fin 9) :
    get 32 (plus (four.filter (sub (code ({j} : Atom)))) (rimFlag (fields p) x)) i =
      (hits (rim (family p S)) {j}).card := by
  refine count_image (four_nodup.filter _) (fun _ _ => sparse_rim _ _ _)
    ((four_size _).trans_lt (by decide)) code code_inj _ ?_
  intro k
  rw [List.mem_filter]
  constructor
  · rintro ⟨⟨hk,hs⟩,hv⟩
    obtain ⟨T,hT,rfl⟩ := of_four hk
    exact ⟨T,mem_hits.mpr ⟨(g.rim_iff hT).mp hv,code_sub.mp hs⟩,rfl⟩
  rintro ⟨T,hT,rfl⟩
  obtain ⟨hu,hv⟩ := mem_hits.mp hT
  have ht := (mem_rim.mp hu).1
  exact ⟨⟨(four_code T).mpr ht,code_sub.mpr hv⟩,(g.rim_iff ht).mpr hu⟩

end At
end RankCompetition.NR01.Odd.Ten.Fast
