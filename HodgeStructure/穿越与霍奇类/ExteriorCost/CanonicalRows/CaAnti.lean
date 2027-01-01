import CaCofactor

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

theorem slots_neg (s : Finset ι) (p a : ι → A) (α : List (ι → A))
    (h : ∀ i j, i ≠ j → p i * a j = -(a j * p i)) :
    slots s (p :: a :: α) = -slots s (a :: p :: α) := by
  have hs : ∀ i j, i ∈ s ∧ j ∈ s.erase i ↔ i ∈ s.erase j ∧ j ∈ s := by
    intro i j
    simp only [Finset.mem_erase, ne_comm (a := j) (b := i)]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩, fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  simp only [slots_cons, Finset.mul_sum]
  rw [Finset.sum_comm' hs,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, h i j (Finset.mem_erase.mp hi).1, neg_mul, mul_assoc,Finset.erase_right_comm]

def total (s : Finset ι) (w : V) := ∑ i ∈ s, D.odd w i

theorem total_step (s : Finset ι) (w v : V) {i : ι} (hi : i ∈ s) :
    total D s w * D.odd v i =
      D.pair w v • D.pt i - D.odd v i * total D (s.erase i) w := by
  unfold total
  rw [← s.sum_erase_add (D.odd w) hi,add_mul,D.same,Finset.sum_mul,Finset.mul_sum]
  have eq : ∀ j ∈ s.erase i, D.odd w j * D.odd v i = -(D.odd v i * D.odd w j) :=
    fun j hj => D.anti w v j i (Finset.mem_erase.mp hj).1
  rw [Finset.sum_congr rfl eq, Finset.sum_neg_distrib,add_comm,sub_eq_add_neg]

end CanonicalRows
