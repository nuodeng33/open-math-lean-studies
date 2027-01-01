import TriadSimple

open Finset

namespace KSTriad

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

theorem filled (z : At I → G) (hz : OnlyRows z)
    (A B : Finset (At I)) (h : (∑ x ∈ A, z x) + (∑ x ∈ B, z x) = 0)
    (i : I) (hi : (i,0) ∈ A) (a : Fin 3) :
    (i,a) ∈ A ∪ B := by
  have hc : ∑ t, (occ A t + occ B t) • z t = 0 := by
    simp only [add_smul, sum_add_distrib, read_occ, h]
  have hs := hz _ hc i 0 a
  by_contra hn
  have h1 : (i,a) ∉ A := fun hh => hn (mem_union_left _ hh)
  have h2 : (i,a) ∉ B := fun hh => hn (mem_union_right _ hh)
  simp only [occ, hi, h1, h2, ite_true, ite_false] at hs
  split at hs <;> omega

/-- Below the midpoint one can force failure of invariance under negation. -/
theorem asymmetric (z : At I → G) (hz : OnlyRows z)
    {k : ℕ} (hk : 0 < k) (hu : k * 2 < Fintype.card I * 3) :
    ∃ A : Finset (At I), A.card = k ∧ ∀ B : Finset (At I), B.card = k →
      (∑ x ∈ B, z x) ≠ -(∑ x ∈ A, z x) := by
  obtain ⟨D,_,hd⟩ := Finset.exists_subset_card_eq (s := (univ : Finset I))
    (n := min k (Fintype.card I)) (by simp)
  let T := D ×ˢ ({0} : Finset (Fin 3))
  have ht : T.card ≤ k := by simp [T,hd]
  have htot : k ≤ Fintype.card (At I) := by
    simp only [At, Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨A,ha,hac⟩ := Finset.exists_superset_card_eq ht htot
  refine ⟨A,hac,?_⟩
  intro B hb he
  have hs : (∑ x ∈ A, z x) + (∑ x ∈ B, z x) = 0 := by rw [he,add_neg_cancel]
  have hsub : D ×ˢ (univ : Finset (Fin 3)) ⊆ A ∪ B := by
    rintro ⟨i,a⟩ hh
    have hi := (Finset.mem_product.mp hh).1
    exact filled z hz A B hs i (ha (by simp [T,hi])) a
  have he' := (card_le_card hsub).trans (card_union_le A B)
  rw [card_product,card_univ,Fintype.card_fin,hd,hac,hb] at he'
  omega

end KSTriad