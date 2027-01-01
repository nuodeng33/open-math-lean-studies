import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import NodeJumpJoint

/-! Reconstruct every trace-free table from the specified units. -/

namespace NodeJump
variable {I K : Type*} [Field K] {L : Set (Tables I K)}

theorem sum_mem {A : Type*} (hl : Lin L) (hz : 0 ∈ L) (s : Finset A)
    (x : A → Tables I K) (hx : ∀ a, x a ∈ L) : (∑ a ∈ s, x a) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e : x a + ∑ i ∈ s, x i =
        (fun p => x a p - (-1 : K) * (∑ i ∈ s, x i) p) := by ext; simp
    rw [e]
    exact hl.1 _ (hx a) _ ih _

variable [Fintype I] [DecidableEq I]

def row (x : Tables I K) (t i : I) : Tables I K := fun p =>
  (if i = p.1 then x p else 0) - x (i,i) * elt t t p

theorem expand (x : Tables I K) (t i : I) :
    row x t i = ∑ j : I, (fun p => x (i,j) *
      (if i = j then elt i i p - elt t t p else elt i j p)) := by
  funext p
  obtain ⟨a,b⟩ := p
  rw [Finset.sum_apply]
  have he (j : I) :
      x (i,j) * (if i = j then elt i i (a,b) - elt t t (a,b) else elt i j (a,b)) =
      x (i,j) * elt i j (a,b) -
        (if i = j then x (i,i) * elt t t (a,b) else 0) := by
    split
    · subst j
      ring
    simp
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have hrow : ∑ j : I, x (i,j) * elt i j (a,b) =
      if i = a then x (a,b) else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : i = a <;> simp [elt,h,eq_comm]
    · intro j _ hj
      simp [elt,Ne.symm hj]
    · simp
  rw [hrow]
  simp [row]

theorem row_in (hl : Lin L) (hz : 0 ∈ L) (hs : ContainsSL L)
    (x : Tables I K) (t i : I) : row x t i ∈ L := by
  rw [expand]
  apply sum_mem hl hz
  intro j
  apply hl.2
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte]
    by_cases h' : i = t
    · subst i
      simpa
    exact (hs i t h').2
  simp only [h,↓reduceIte]
  exact (hs i j h).1

theorem reconstruct {x : Tables I K} (ht : ∑ i : I, x (i,i) = 0) (t : I) :
    (∑ i : I, row x t i) = x := by
  funext p
  rw [Finset.sum_apply]
  simp only [row]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,ht]
  simp

theorem span [Nonempty I] (hl : Lin L) (hz : 0 ∈ L) (hs : ContainsSL L)
    {x : Tables I K} (ht : ∑ i : I, x (i,i) = 0) : x ∈ L := by
  obtain ⟨t⟩ := ‹Nonempty I›
  exact (reconstruct ht t) ▸ sum_mem hl hz Finset.univ _ (row_in hl hz hs x t)

end NodeJump
