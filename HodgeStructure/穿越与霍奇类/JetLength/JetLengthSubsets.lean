import JetLengthCost

namespace JetLength

open Finset
variable (I : Type) [Fintype I] [DecidableEq I]

def smallSets (k : ℕ) := ((univ : Finset I).powerset).filter (fun A => A.card ≤ k)

def slots (k : ℕ) (S : ↥(smallSets I k)) := S.val

theorem bounded_table (k : ℕ) :
    available (slots I k) = smallSets I k := by
  ext S
  rw [active_iff]
  constructor
  · rintro ⟨A,hA⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (card_le_card hA).trans (mem_filter.mp A.prop).2⟩
  exact fun h => ⟨⟨S,h⟩, Subset.refl _⟩

theorem count_table (k : ℕ) :
    (smallSets I k).card = ∑ j ∈ range (k+1), (Fintype.card I).choose j := by
  have he : smallSets I k = (range (k+1)).biUnion
      (fun j => (univ : Finset I).powersetCard j) := by
    ext S
    simp [smallSets]
  rw [he,card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

theorem at_most (K : Type) [Field K] (k : ℕ) :
    IsLeast {m | attain (axisLabels K (slots I k)) m}
      (∑ j ∈ range (k+1), (Fintype.card I).choose j) := by
  let e : ↥(smallSets I k) := ⟨∅,by simp [smallSets]⟩
  have h := independent_price K (slots I k) e
  rw [bounded_table,count_table] at h
  exact h

end JetLength
