import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-! An explicit seventh-degree table. The four groups may be arbitrary.
With sizes 11, 11, 11, 10, the table has at most 2464 rows. -/
namespace Seventh
open Finset
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def wt (x : ι → ℕ) : ℕ := ∑ i, x i

def spike (i : ι) (t : ℕ) (j : ι) : ℕ := if j = i then t else 0

omit [Fintype ι] in
def table (b : ι → Fin 4) (u : ι → ℕ) : Prop :=
  (∃ i, u = spike i 7) ∨
  (∃ i j, i ≠ j ∧ u = fun k ↦ spike i 4 k + spike j 3 k) ∨
  (∃ i j k, i < j ∧ j < k ∧ b i = b j ∧ b j = b k ∧
      u = fun t ↦ spike i 3 t + spike j 2 t + spike k 2 t)

theorem packetWt {b : ι → Fin 4} {u : ι → ℕ} (h : table b u) : wt u = 7 := by
  rcases h with ⟨i,rfl⟩ | ⟨i,j,_,rfl⟩ | ⟨i,j,k,_,_,_,_,rfl⟩ <;>
    simp [wt,spike,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem triple (s : Finset ι) (h : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let i := s.min' hne
  have hi : i ∈ s := s.min'_mem hne
  let t := s.erase i
  have ht : t.card = s.card-1 := Finset.card_erase_of_mem hi
  have ht' : t.Nonempty := Finset.card_pos.mp (by omega)
  let k := t.max' ht'
  have hk : k ∈ t := t.max'_mem ht'
  have htk : (t.erase k).card = t.card-1 := Finset.card_erase_of_mem hk
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (t.erase k).card by omega)
  obtain ⟨hjk,hjt⟩ := Finset.mem_erase.mp hj
  obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hjt
  exact ⟨i,hi,j,hjs,k,(Finset.mem_erase.mp hk).2,
    lt_of_le_of_ne (s.min'_le j hjs) (Ne.symm hji),lt_of_le_of_ne (t.le_max' j hjt) hjk⟩

omit [Fintype ι] in
theorem grouped (s : Finset ι) (b : ι → Fin 4) (hs : 8 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k ∧ b i = b j ∧ b j = b k := by
  have summ : (∑ t : Fin 4, (s.filter (fun i ↦ b i = t)).card) = s.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  obtain ⟨t,ht⟩ : ∃ t : Fin 4, 2 < (s.filter (fun i ↦ b i = t)).card := by
    by_contra! hn
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ hn t)
    rw [summ] at hb
    simp at hb
    omega
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk⟩ := triple _ ht
  obtain ⟨hi,hbi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hbj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk,hbk⟩ := Finset.mem_filter.mp hk
  exact ⟨i,hi,j,hj,k,hk,hij,hjk,hbi.trans hbj.symm,hbj.trans hbk.symm⟩

end Seventh
