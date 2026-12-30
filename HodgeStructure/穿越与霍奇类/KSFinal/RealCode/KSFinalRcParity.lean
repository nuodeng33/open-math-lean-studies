import KSFinalRcAssembly

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ones (s : Choice ι) : ℕ := ∑ i, (s i).toNat
def evenCode (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Choice ι) :=
  Finset.univ.filter fun s => ones s % 2 = 0

def flip (s : Choice ι) (i : ι) : Choice ι := fun j => if j = i then !s j else s j

theorem mem_even (s : Choice ι) : s ∈ evenCode ι ↔ ones s % 2 = 0 := by
  simp [evenCode]

theorem all_zero : (fun _ => false) ∈ evenCode ι := by simp [mem_even, ones]

theorem flip_one (s : Choice ι) (i : ι) :
    ones (flip s i) + (s i).toNat + (s i).toNat = ones s + 1 := by
  have f : ∑ j ∈ Finset.univ.erase i, ((flip s i) j).toNat =
      ∑ j ∈ Finset.univ.erase i, (s j).toNat := by
    exact Finset.sum_congr rfl fun j hj => by simp [flip, (Finset.mem_erase.mp hj).1]
  unfold ones
  rw [← Finset.sum_erase_add _ (fun j => ((flip s i) j).toNat) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => (s j).toNat) (Finset.mem_univ i), f]
  simp only [flip, ↓reduceIte]
  cases s i <;> simp

theorem flip_odd {s : Choice ι} (h : ones s % 2 = 1) (i : ι) :
    flip s i ∈ evenCode ι := by
  rw [mem_even]
  have := flip_one s i
  omega

/-- Every prescribed set of signs omitting one coordinate extends to the code. -/
theorem puncture (s : Choice ι) (i : ι) :
    ∃ t ∈ evenCode ι, ∀ j, j ≠ i → t j = s j := by
  by_cases h : ones s % 2 = 0
  · exact ⟨s,(mem_even s).mpr h, fun _ _ => rfl⟩
  exact ⟨flip s i, flip_odd (by omega) i, fun j hj => by simp [flip,hj]⟩

theorem third_bit (hn : 3 ≤ Fintype.card ι) (i j : ι) :
    ∃ k : ι, k ≠ i ∧ k ≠ j := by
  have lt : ({i,j} : Finset ι).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    have z := Finset.card_insert_le i ({j} : Finset ι)
    rw [Finset.card_singleton] at z
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨k,by simpa using hk⟩

theorem pairwise_even (hn : 3 ≤ Fintype.card ι) : PairwiseFull (evenCode ι) := by
  constructor
  · intro i p
    obtain ⟨k,e,_⟩ := third_bit hn i i
    obtain ⟨s,hs,h⟩ := puncture (fun _ => p) k
    exact ⟨s,hs,h i e.symm⟩
  · intro i j n p q
    obtain ⟨k,e,f⟩ := third_bit hn i j
    obtain ⟨s,hs,h⟩ := puncture (fun x => if x = i then p else q) k
    exact ⟨s,hs,by simpa using h i e.symm, by simpa [n.symm] using h j f.symm⟩

end RealCode
end KSFinal
