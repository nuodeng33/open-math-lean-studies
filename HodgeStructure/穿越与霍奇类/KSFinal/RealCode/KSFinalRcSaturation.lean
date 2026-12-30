import KSFinalRcDefect

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The selected weights of one source except for the position at which a
conjugate diverges from the requested signs. -/
def almost (x : Counts ι) (j : ι) : ℕ := ∑ i ∈ Finset.univ.erase j, x i

theorem saturated_row (x y : κ → Counts ι) (m : Counts κ) (w : ℕ)
    (target : ∀ i, w ≤ ∑ l, x l i)
    (budget : ∑ l, m l = (Fintype.card ι - 1)*w)
    (j : ι) (fits : ∀ l, almost (x l) j + y l j ≤ m l) :
    ∀ l, almost (x l) j = m l ∧ y l j = 0 := by
  have low : (Fintype.card ι - 1)*w ≤ ∑ l, almost (x l) j := by
    calc
      _ = ∑ _ ∈ Finset.univ.erase j, w := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ ≤ ∑ i ∈ Finset.univ.erase j, ∑ l, x l i :=
        Finset.sum_le_sum fun i _ => target i
      _ = _ := Finset.sum_comm
  have each : ∀ l ∈ (Finset.univ : Finset κ), almost (x l) j ≤ m l :=
    fun l _ => (Nat.le_add_right _ _).trans (fits l)
  have eq : ∑ l, almost (x l) j = ∑ l, m l :=
    le_antisymm (Finset.sum_le_sum each) (budget.trans_le low)
  intro l
  have e := (Finset.sum_eq_sum_iff_of_le each).mp eq l (Finset.mem_univ l)
  have := fits l
  exact ⟨e, by omega⟩

theorem same_height (x : Counts ι) (m : ℕ) (h : ∀ j, almost x j = m)
    (i j : ι) : x i = x j := by
  have a : almost x i + x i = total x := Finset.sum_erase_add _ x (Finset.mem_univ i)
  have b : almost x j + x j = total x := Finset.sum_erase_add _ x (Finset.mem_univ j)
  rw [h] at a b
  omega

theorem forced_source [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (x y : κ → Counts ι) (m : Counts κ) (w : ℕ)
    (target : ∀ i, w ≤ ∑ l, x l i)
    (budget : ∑ l, m l = (Fintype.card ι - 1)*w)
    (fits : ∀ j l, almost (x l) j + y l j ≤ m l) :
    ∃ k : Counts κ, (∑ l, k l) = w ∧
      (∀ l, m l = (Fintype.card ι - 1) * k l) ∧
      (∀ l i, x l i = k l ∧ y l i = 0) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let k : Counts κ := fun l => x l i
  have h j := saturated_row x y m w target budget j (fits j)
  have a l j : x l j = k l := same_height _ (m l) (fun p => (h p l).1) j i
  have p l : m l = (Fintype.card ι - 1) * k l := by
    rw [← (h i l).1]
    unfold almost
    simp [a l, Finset.card_erase_of_mem (Finset.mem_univ i)]
  refine ⟨k,?_,p,fun l j => ⟨a l j,(h j l).2⟩⟩
  have q : (Fintype.card ι - 1)*(∑ l, k l) = (Fintype.card ι - 1)*w := by
    rw [Finset.mul_sum,← budget]
    exact Finset.sum_congr rfl fun l _ => (p l).symm
  exact Nat.eq_of_mul_eq_mul_left (by omega) q

end RealCode
end KSFinal
