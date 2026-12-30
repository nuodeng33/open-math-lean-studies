module

public import LogRank.LayersCountsBase

/-! Counting one level in the link of each vertex of a lower family. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rigid

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))}

def layerCount (F : Finset (Finset (Fin n))) (k : ℕ) :=
  (F.filter fun a => a.card = k).card

def link (F : Finset (Finset (Fin n))) (x : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun a => x ∉ a ∧ insert x a ∈ F

theorem mem_link {x : Fin n} {a : Finset (Fin n)} :
    a ∈ link F x ↔ x ∉ a ∧ insert x a ∈ F := by simp [link]

theorem lower_link (hf : Layers.lower F) (x : Fin n) : Layers.lower (link F x) := by
  intro a b ha hb
  obtain ⟨hx,h⟩ := mem_link.mp ha
  exact mem_link.mpr ⟨fun he => hx (hb he),hf h (insert_subset_insert x hb)⟩

private theorem link_eq (F : Finset (Finset (Fin n))) (x : Fin n) (k : ℕ) :
    layerCount (link F x) k =
      ((F.filter fun a => a.card = k+1).filter fun a => x ∈ a).card := by
  unfold layerCount
  apply card_bij (fun a _ => insert x a)
  · intro a ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    obtain ⟨hx,h⟩ := mem_link.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,(card_insert_of_notMem hx).trans
      (congrArg Nat.succ hk)⟩,mem_insert_self _ _⟩
  · intro a ha b hb he
    have h := congrArg (fun t => Finset.erase t x) he
    simpa only [erase_insert (mem_link.mp (mem_filter.mp ha).1).1,
      erase_insert (mem_link.mp (mem_filter.mp hb).1).1] using h
  · intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨h,hk⟩ := mem_filter.mp ha
    have he := insert_erase hx
    refine ⟨a.erase x,mem_filter.mpr ⟨mem_link.mpr ⟨notMem_erase _ _,he.symm ▸ h⟩,?_⟩,he⟩
    exact Nat.add_right_cancel ((card_erase_add_one hx).trans hk)

theorem link_bound (hf : Layers.lower F) (x : Fin n) (k : ℕ) :
    layerCount (link F x) (k+1) + layerCount (link F x) k ≤ layerCount F (k+1) := by
  rw [Nat.add_comm,link_eq F x k]
  let D := F.filter fun a => a.card = k+1
  apply le_trans _ (card_filter_add_card_filter_not (s := D) (fun a => x ∈ a)).le
  apply Nat.add_le_add_left
  apply card_le_card
  intro a ha
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  obtain ⟨hx,h⟩ := mem_link.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf h (subset_insert _ _),hk⟩,hx⟩

theorem link_sum (F : Finset (Finset (Fin n))) (k : ℕ) :
    ∑ x, layerCount (link F x) k = (k+1) * layerCount F (k+1) := by
  let D := F.filter fun a => a.card = k+1
  calc
    _ = ∑ x : Fin n, ∑ a ∈ D, if x ∈ a then 1 else 0 := by
      simp [D,link_eq]
    _ = ∑ a ∈ D, a.card := by rw [sum_comm]; simp
    _ = ∑ _a ∈ D, (k+1) := sum_congr rfl fun _ ha => (mem_filter.mp ha).2
    _ = _ := by simp [D,layerCount,Nat.mul_comm]

theorem empty_next (hf : Layers.lower F) {k : ℕ} (he : layerCount F k = 0) :
    layerCount F (k+1) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
  have hc : (a.erase x).card = k := Nat.add_right_cancel ((card_erase_add_one hx).trans hk)
  have hm : a.erase x ∈ F.filter fun b => b.card = k :=
    mem_filter.mpr ⟨hf ha (erase_subset _ _),hc⟩
  exact (card_pos.mpr ⟨_,hm⟩).ne' he

end LogRank.Rigid
