module

public import LogRank.LayersBasisSelect

/-! Multiplication by a sign toggles its index. A dependent
monomial stays dependent when a previously unused index is inserted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset

variable {X : Type} {n : ℕ} {S T : Finset (Fin n)}

def mon (v : Fin n → X → ℝ) : ListMap n X := fun S => ∏ i ∈ S, v i

theorem mon_insert (v : Fin n → X → ℝ) {i : Fin n} (hi : i ∉ S) :
    mon v (insert i S) = v i * mon v S :=
  prod_insert hi

theorem mon_erase {v : Fin n → X → ℝ} (hv : ∀ i, v i * v i = 1)
    {i : Fin n} (hi : i ∈ S) : v i * mon v S = mon v (S.erase i) := by
  unfold mon
  rw [← mul_prod_erase S v hi,← mul_assoc,hv,one_mul]

private theorem dependent_insert {v : Fin n → X → ℝ} (hv : ∀ i, v i * v i = 1)
    (h : mon v S ∈ earlier (mon v) S) {i : Fin n} (hi : i ∉ S) :
    mon v (insert i S) ∈ earlier (mon v) (insert i S) := by
  rw [mon_insert v hi]
  apply Halo.mul_span h
  rintro ⟨T,hT⟩
  change v i * mon v T ∈ _
  by_cases ht : i ∈ T
  · rw [mon_erase hv ht]
    apply earlier_mem
    apply stamp_lt_card
    rw [card_insert_of_notMem hi]
    exact Nat.lt_succ_of_le (card_erase_le.trans (card_le_stamp hT.le))
  rw [← mon_insert v ht]
  exact earlier_mem (stamp_insert_lt hT ht hi)

private theorem dependent_union {v : Fin n → X → ℝ} (hv : ∀ i, v i * v i = 1)
    (h : mon v S ∈ earlier (mon v) S) (T : Finset (Fin n)) :
    mon v (T ∪ S) ∈ earlier (mon v) (T ∪ S) := by
  induction T using Finset.induction_on with
  | empty => simpa only [empty_union] using h
  | @insert i T _ ih =>
    rw [insert_union]
    by_cases hi : i ∈ T ∪ S
    · rwa [insert_eq_of_mem hi]
    exact dependent_insert hv ih hi

theorem mon_lower {v : Fin n → X → ℝ} (hv : ∀ i, v i * v i = 1)
    (h : S ∈ chosen (mon v)) (ht : T ⊆ S) : T ∈ chosen (mon v) := by
  apply mem_chosen.mpr
  intro he
  apply mem_chosen.mp h
  simpa only [union_eq_left.mpr ht] using dependent_union hv he S

theorem chosen_scale (v : ListMap n X) {b : X → ℝ} (hb : b * b = 1) :
    chosen (fun S => b * v S) = chosen v := by
  ext S
  rw [mem_chosen,mem_chosen]
  apply not_congr
  constructor
  · intro h
    have hh : b * (b * v S) ∈ earlier v S := by
      apply Halo.mul_span h
      rintro ⟨T,hT⟩
      change b * (b * v T) ∈ _
      rw [← mul_assoc,hb,one_mul]
      exact earlier_mem hT
    rwa [← mul_assoc,hb,one_mul] at hh
  intro h
  apply Halo.mul_span h
  rintro ⟨T,hT⟩
  exact earlier_mem (v := fun S => b * v S) hT

end LogRank.Layers
