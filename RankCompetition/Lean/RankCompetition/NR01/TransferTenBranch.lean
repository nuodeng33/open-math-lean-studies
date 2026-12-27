module

public import RankCompetition.NR01.TransferTenAt

/-! Every low-degree indication in one field has precisely its
ordinary interpretation on the represented family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i : ℕ} {S : Finset Ix} {x : Layer} {A T : Atom}

lemma around_length (h : Board p) (a : Ix) :
    (around (fields p) a.val).length ≤ 5 := by
  have hh : ((around (fields p) a.val).toFinset).card ≤
      (near (family p univ) (maskCell p a)).card := by
    refine card_le_card_of_injOn (fun j => maskCell p (Fin.ofNat 30 j)) ?_ ?_
    · intro j hj
      obtain ⟨hk,he⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
      have hv : (Fin.ofNat 30 j).val = j := Nat.mod_eq_of_lt ((ids_mem _).mp hk)
      exact mem_near.mpr ⟨mem_image_of_mem _ (mem_univ _),
        (linked_iff h.small a _).mp (by rw [hv];exact he)⟩
    intro j hj k hk he
    have hj' : (Fin.ofNat 30 j).val = j :=
      Nat.mod_eq_of_lt ((ids_mem _).mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1)
    have hk' : (Fin.ofNat 30 k).val = k :=
      Nat.mod_eq_of_lt ((ids_mem _).mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).1)
    exact hj'.symm.trans ((congrArg Fin.val (h.inj he)).trans hk')
  rw [List.toFinset_card_of_nodup (show (around (fields p) a.val).Nodup from ids_nodup.filter _)] at hh
  apply hh.trans
  apply (degree_bound h.uniform (mem_image_of_mem _ (mem_univ a)) (D:=maskCell p a) ?_).trans_eq
    (h.complete a)
  intro Y hy
  obtain ⟨j,hj,_,he⟩ := unique_out inter_subset_left (mem_near.mp hy).2 (h.complete a)
  exact ⟨j,hj,he⟩

lemma degree_small (h : Board p) (a : Ix) (x : Layer) (j : ℕ) :
    get 32 (degree (fields p) x a.val) j < 8 := by
  have hl := around_length h a
  rw [degree,get_plus (fun k _ => sparse_plane _ _) (by omega)]
  exact (List.length_filter_le _ _).trans_lt (by omega)

lemma labels_small (p : ℕ) (x : Layer) (j : ℕ) :
    get 32 (countLabels p x) j < 16 := by
  rw [countLabels,get_plus (fun k _ => sparse_seen _ _ _) (by decide)]
  exact (List.length_filter_le _ _).trans_lt (by decide)

namespace At
variable (g : At p x i S)

include g in
lemma few_degree (a : Ix) {k : ℕ} (hk : k ≤ 8) :
    onBit (few x (degree (fields p) x a.val) k) i ↔
      (near (family p S) (maskCell p a)).card < k := by
  rw [few_iff g.bound hk (fun j _ => degree_small g.board a x j),g.neighbor_count]

include g in
lemma labels_test {k : ℕ} (hk : k < 16) :
    onBit (how (fields p) x k) i ↔ (lower (family p S) 1).card = k := by
  rw [how,equalCount_iff g.bound hk (fun j _ => labels_small _ _ j),g.label_count]

end At
end RankCompetition.NR01.Odd.Ten.Fast
