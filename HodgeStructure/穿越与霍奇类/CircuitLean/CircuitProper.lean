import CircuitJoint

/-! Every unrestricted table test on a proper set of labels extends to
a centered test. A spare label can absorb the whole omitted sum. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]

def Restricted (T : Finset I) (a : Row I → R) : Prop :=
  ∀ m, a m ≠ 0 → Valid m ∧ ∀ i ∉ T, m.1 i = i ∧ i ∉ m.2

theorem compensate {T : Finset I} {r : I} (hr : r ∉ T) (q : I → I → R) :
    ∃ u, (∀ S, Centered S u) ∧ ∀ i j, j ∈ T → u i j = q i j := by
  let u (i j : I) := q i j - (if r = j then ∑ z, q i z else 0)
  refine ⟨u,?_,?_⟩
  · intro _ i _
    simp [u,sum_sub_distrib]
  · intro i j hj
    have e : r ≠ j := fun h => hr (h.symm ▸ hj)
    simp [u,e]

omit [Fintype I] [LinearOrder I] in
theorem no_external {T S : Finset I} {m : Row I} (h : Hit m S)
    (hs : ∀ i ∉ T, m.1 i = i ∧ i ∉ m.2) {j : I} (hj : j ∈ S) :
    m.1 j ∈ T := by
  by_contra hn
  obtain ⟨e,he⟩ := hs _ hn
  rw [h.1.1 j] at e
  rw [←e] at he
  exact he ((h.2.1 _ e.symm).mp hj)

theorem proper_reads {T : Finset I} {r : I} (hr : r ∉ T) (S : Finset I)
    (q : I → I → R) :
    ∃ u, Centered S u ∧ ∀ a, Restricted T a → table a S q = table a S u := by
  classical
  obtain ⟨u,hu,he⟩ := compensate hr q
  refine ⟨u,hu _,?_⟩
  intro a ha
  unfold table
  apply sum_congr rfl
  intro m _
  by_cases h : a m = 0
  · rw [h,zero_mul,zero_mul]
  by_cases hs : Hit m S
  · simp only [weight,ite_eq_left hs]
    congr 1
    apply prod_congr rfl
    intro j hj
    exact (he _ _ (no_external hs (ha m h).2 hj)).symm
  · simp [weight,hs]

theorem proper_unique {T : Finset I} {r : I} (hr : r ∉ T)
    {a : Row I → R} (ha : Restricted T a) (h : Invisible a) : a = 0 := by
  apply independent (fun _ hn => (ha _ hn).1)
  intro S q
  obtain ⟨u,hu,eq⟩ := proper_reads hr S q
  exact (eq _ ha).trans (h _ _ hu)

end
end CircuitLabels
