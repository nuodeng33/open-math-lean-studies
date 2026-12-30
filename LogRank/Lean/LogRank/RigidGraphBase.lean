module

public import LogRank.LayersCountsBase
import Mathlib.Data.Nat.Sqrt

/-! Incident pairs determine every member of a lower family containing
a fixed vertex. Double counting finds a cheap vertex in any large set. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rigid

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))}

def edges (F : Finset (Finset (Fin n))) := F.filter fun a => a.card = 2

def incident (F : Finset (Finset (Fin n))) (x : Fin n) :=
  (edges F).filter fun a => x ∈ a

private theorem edge_count (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    ∑ x ∈ S, (incident F x).card ≤ 2 * (edges F).card := by
  calc
    _ = ∑ x ∈ S, ∑ a ∈ edges F, if x ∈ a then 1 else 0 := by
      simp [incident]
    _ = ∑ a ∈ edges F, (S ∩ a).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _a ∈ edges F, 2 := by
      refine sum_le_sum fun a ha => ?_
      rw [← (mem_filter.mp ha).2]
      exact card_le_card inter_subset_right
    _ = _ := by simp [Nat.mul_comm]

theorem low_vertex (S : Finset (Fin n)) (hs : Nat.sqrt (2 * (edges F).card) < S.card) :
    ∃ x ∈ S, (incident F x).card ≤ Nat.sqrt (2 * (edges F).card) := by
  let d := Nat.sqrt (2 * (edges F).card)
  by_contra! he
  have h : (d+1) * (d+1) ≤ 2 * (edges F).card := calc
    _ ≤ S.card * (d+1) := Nat.mul_le_mul_right _ hs
    _ = ∑ _x ∈ S, (d+1) := by simp
    _ ≤ ∑ x ∈ S, (incident F x).card := sum_le_sum fun x hx => he x hx
    _ ≤ _ := edge_count F S
  exact (Nat.lt_succ_sqrt _).not_ge h

private theorem recover (hf : Layers.lower F) {x : Fin n} {a b : Finset (Fin n)}
    (ha : a ∈ F) (hx : x ∈ a) (hy : x ∈ b)
    (he : (incident F x).filter (· ⊆ a) = (incident F x).filter (· ⊆ b)) :
    a ⊆ b := by
  intro y hya
  by_cases hxy : x = y
  · exact hxy ▸ hy
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a :=
    insert_subset hx (singleton_subset_iff.mpr hya)
  have h : ({x, y} : Finset (Fin n)) ∈ (incident F x).filter (· ⊆ a) := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨hf ha hsub, by simp [hxy]⟩, by simp⟩, hsub⟩
  rw [he] at h
  exact (mem_filter.mp h).2 (by simp)

theorem containing_count (hf : Layers.lower F) (x : Fin n) :
    (F.filter fun a => x ∈ a).card ≤ 2 ^ (incident F x).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun a => (incident F x).filter (· ⊆ a))
  · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
  intro a ha b hb he
  obtain ⟨ha, hxa⟩ := mem_filter.mp ha
  obtain ⟨hb, hxb⟩ := mem_filter.mp hb
  exact Subset.antisymm (recover hf ha hxa hxb he) (recover hf hb hxb hxa he.symm)

end LogRank.Rigid
