module

public import RankCompetition.NR01.ShadowConsecutive

/-!
# The dimension obstruction when both projections select every vertex
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {z : Fin n}

omit [NeZero n] in
theorem star_degree (i : Fin n) :
    d ≤ ∑ s ∈ (F.A i)ᶜ, ((F.block (insert s (F.A i))).erase i).card := by
  let P (s : Fin r) := (F.block (insert s (F.A i))).erase i
  have hex (t : Fin r) : ∃ y : Fin n, t ∈ F.A i → t ∉ F.A y ∧ (F.A i).erase t ⊆ F.A y := by
    by_cases ht : t ∈ F.A i
    · obtain ⟨y,hy,_⟩ := F.move ht
      exact ⟨y,fun _ => hy⟩
    exact ⟨i,fun h => (ht h).elim⟩
  choose f hf using hex
  have hinj : Set.InjOn f (↑(F.A i) : Set (Fin r)) := by
    intro t ht s hs e
    by_contra hn
    have he := (hf _ hs).2 (mem_erase.mpr ⟨hn,ht⟩)
    rw [← e] at he
    exact (hf _ ht).1 he
  have hsub : (F.A i).image f ⊆ (F.A i)ᶜ.biUnion P := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,h'⟩ := hf _ ht
    have he : (F.A (f t) \ (F.A i).erase t).card = 1 := by
      rw [card_sdiff_of_subset h',F.cols.1]
      have h0 := card_erase_add_one ht
      rw [F.cols.1] at h0
      omega
    obtain ⟨s,hs⟩ := card_eq_one.mp he
    obtain ⟨hm,ho⟩ := mem_sdiff.mp
      (show s ∈ F.A (f t) \ (F.A i).erase t by rw [hs];simp)
    have hss : s ∉ F.A i := fun h =>
      ho (mem_erase.mpr ⟨fun e => hn (e ▸ hm),h⟩)
    refine mem_biUnion.mpr ⟨s,mem_compl.mpr hss,mem_erase.mpr ⟨fun e => hn (e.symm ▸ ht),
      F.mem_block.mpr ?_⟩⟩
    intro a ha
    by_cases h : a ∈ F.A i
    · exact mem_insert_of_mem h
    have hk : a ∈ F.A (f t) \ (F.A i).erase t :=
      mem_sdiff.mpr ⟨ha,fun e => h (mem_erase.mp e).2⟩
    rw [hs] at hk
    exact mem_insert.mpr (Or.inl (mem_singleton.mp hk))
  have hle := (card_le_card hsub).trans card_biUnion_le
  rw [card_image_of_injOn hinj,F.cols.1] at hle
  exact hle

omit [NeZero n] in
theorem block_entry (hx : x ∈ F.block (insert s (F.A i))) (hne : x ≠ i) :
    s ∈ F.A x := by
  by_contra hn
  have hsub : F.A x ⊆ F.A i :=
    fun _ h => (mem_insert.mp (F.mem_block.mp hx h)).resolve_left (fun e => hn (e ▸ h))
  exact hne (F.A_inj (eq_of_subset_of_card_le hsub (by rw [F.cols.1,F.cols.1])))

omit [NeZero n] in
theorem triple_exists (hd : r < 2*d) (i : Fin n) :
    ∃ U : Finset (Fin r), U.card = d+1 ∧ 3 ≤ (F.block U).card := by
  by_contra! h
  have hle (s : Fin r) (hs : s ∈ (F.A i)ᶜ) :
      ((F.block (insert s (F.A i))).erase i).card ≤ 1 := by
    have hsize : (insert s (F.A i)).card = d+1 := by
      rw [card_insert_of_notMem (mem_compl.mp hs),F.cols.1]
    have := h _ hsize
    have := card_erase_add_one
      (show i ∈ F.block (insert s (F.A i)) from F.mem_block.mpr (subset_insert _ _))
    omega
  have he := (F.star_degree i).trans (sum_le_sum hle)
  rw [sum_const,smul_eq_mul,card_compl,F.cols.1,Fintype.card_fin] at he
  omega

theorem route (hc : Nat.Coprime 3 n) (hs : 2*(d+1) < n)
    (hu : U.card = d+1) (hcard : 3 ≤ (F.block U).card) (hi : i ∈ F.block U) :
    i-1 ∈ F.block U ∨ i+1 ∈ F.block U := by
  obtain ⟨z,hz⟩ := F.consecutive_triple hc hs hu hcard
  rw [hz] at hi ⊢
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · right; rw [sub_add_cancel];simp
  · left;simp
  left;rw [add_sub_cancel_right];simp

theorem center_bound (hc : Nat.Coprime 3 n) (hsize : 2*(d+1) < n)
    (hu : U.card = d+1) (h : F.block U = {i-1,i,i+1}) :
    2*d ≤ r+1 := by
  obtain ⟨s,hs,hn,he⟩ := F.missing hu (show i ∈ F.block U by rw [h];simp)
  have heq : insert s (F.A i) = U := by rw [he,insert_erase hs]
  let f := fun t => ((F.block (insert t (F.A i))).erase i).card
  have h2 : f s ≤ 2 := by
    unfold f
    rw [heq,h]
    have hsub : ({i-1,i,i+1} : Finset (Fin n)).erase i ⊆ {i-1,i+1} := by
      intro y hy
      simp only [mem_erase,mem_insert,mem_singleton] at hy ⊢
      tauto
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  have hle (t : Fin r) (ht : t ∈ (F.A i)ᶜ.erase s) : f t ≤ 1 := by
    obtain ⟨hts,ht'⟩ := mem_erase.mp ht
    have htn := mem_compl.mp ht'
    by_contra! h'
    have hcard : 3 ≤ (F.block (insert t (F.A i))).card := by
      have := card_erase_add_one
        (show i ∈ F.block (insert t (F.A i)) from F.mem_block.mpr (subset_insert _ _))
      unfold f at h'
      omega
    have hsz : (insert t (F.A i)).card = d+1 := by rw [card_insert_of_notMem htn,F.cols.1]
    have hsub : F.block (insert t (F.A i)) ⊆
        (F.block U)ᶜ ∪ ({i} : Finset (Fin n)) := by
      intro x hx
      by_cases he : x = i
      · exact mem_union_right _ (mem_singleton.mpr he)
      apply mem_union_left
      apply mem_compl.mpr
      intro hx'
      rw [← heq] at hx'
      exact htn ((mem_insert.mp (F.mem_block.mp hx' (F.block_entry hx he))).resolve_left hts)
    have hi : i ∈ F.block (insert t (F.A i)) := F.mem_block.mpr (subset_insert _ _)
    rcases F.route hc hsize hsz hcard hi with hp|hp
    · have hn : i-1 ≠ i := by
        intro e
        have e' := congrArg (· + 1) e
        rw [sub_add_cancel] at e'
        exact (cyclic_step F.size i).1 e'
      have hq := (mem_union.mp (hsub hp)).resolve_right (fun e => hn (mem_singleton.mp e))
      exact mem_compl.mp hq (by rw [h];simp)
    have hq := (mem_union.mp (hsub hp)).resolve_right
      (fun e => (cyclic_step F.size i).1 (mem_singleton.mp e).symm)
    exact mem_compl.mp hq (by rw [h];simp)
  have hl := F.star_degree i
  change d ≤ ∑ t ∈ (F.A i)ᶜ, f t at hl
  rw [← add_sum_erase _ _ (mem_compl.mpr hn)] at hl
  have hx := sum_le_sum hle
  rw [sum_const,smul_eq_mul] at hx
  have ht := card_erase_add_one (mem_compl.mpr hn : s ∈ (F.A i)ᶜ)
  rw [card_compl,F.cols.1,Fintype.card_fin] at ht
  omega

include F in
theorem dimension_bound (hc : Nat.Coprime 3 n) (hsize : 2*(d+1) < n) : 2*d ≤ r+1 := by
  by_contra! hd
  obtain ⟨U,hu,hcard⟩ := F.triple_exists (by omega) 0
  obtain ⟨x,hx⟩ := F.consecutive_triple hc hsize hu hcard
  exact hd.not_ge (F.center_bound hc hsize hu hx)

end Joint

end RankCompetition.NR01.Odd.Cubic
