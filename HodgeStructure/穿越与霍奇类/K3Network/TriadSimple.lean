import TriadDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset

namespace KSTriad

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

def occ (A : Finset (At I)) (i : At I) : ℤ := if i ∈ A then 1 else 0

theorem read_occ (z : At I → G) (A : Finset (At I)) :
    ∑ t, occ A t • z t = ∑ t ∈ A, z t := by
  simp only [occ, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  simp

theorem missing (z : At I → G) (hz : OnlyRows z) (A : Finset (At I))
    (ha : ∀ i : I, (i,2) ∉ A)
    (B : Finset (At I)) (hb : B.card = A.card)
    (he : ∑ x ∈ A, z x = ∑ y ∈ B, z y) : B = A := by
  have hc : ∑ t, (occ A t - occ B t) • z t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, read_occ, he, sub_self]
  symm
  apply Finset.eq_of_subset_of_card_le _ hb.le
  rintro ⟨i,a⟩ h
  by_contra hn
  have hh := hz _ hc i a 2
  simp only [occ, h, hn, ha i, ite_true, ite_false] at hh
  split at hh <;> omega

theorem unique_small (z : At I → G) (hz : OnlyRows z)
    (k : ℕ) (hk : k ≤ Fintype.card I * 2) :
    ∃ A : Finset (At I), A.card = k ∧
       ∀ B : Finset (At I), B.card = k → (∑ y ∈ B, z y) = (∑ x ∈ A, z x) → B = A := by
  let T := univ (α := I) ×ˢ ({0,1} : Finset (Fin 3))
  have ht : k ≤ T.card := by simpa [T] using hk
  obtain ⟨A,ha,hn⟩ := Finset.exists_subset_card_eq ht
  refine ⟨A,hn,fun B hb he => missing z hz A ?_ B (hb.trans hn.symm) he.symm⟩
  intro i hi
  have hin : (2 : Fin 3) ∈ ({0,1} : Finset (Fin 3)) := (mem_product.mp (ha hi)).2
  exact (by decide : (2 : Fin 3) ∉ ({0,1} : Finset (Fin 3))) hin

/-- Every exterior length has a simple subset sum. -/
theorem unique_any (z : At I → G) (hz : OnlyRows z)
    (k : ℕ) (hk : k ≤ Fintype.card I * 3) :
    ∃ A : Finset (At I), A.card = k ∧
       ∀ B : Finset (At I), B.card = k → (∑ y ∈ B, z y) = (∑ x ∈ A, z x) → B = A := by
  by_cases hs : k ≤ Fintype.card I * 2
  · exact unique_small z hz k hs
  obtain ⟨A,ha,hu⟩ := unique_small z hz (Fintype.card I * 3 - k) (by omega)
  have ht : Fintype.card (At I) = Fintype.card I * 3 := by
    simp [At]
  refine ⟨Aᶜ, by rw [card_compl, ht, ha]; omega, ?_⟩
  intro B hb he
  have hB : Bᶜ.card = Fintype.card I * 3 - k := by rw [card_compl,ht,hb]
  have he' : (∑ x ∈ Bᶜ, z x) = ∑ y ∈ A, z y := by
    apply add_left_cancel (a := ∑ x ∈ B, z x)
    rw [Finset.sum_add_sum_compl B, he, Finset.sum_compl_add_sum A]
  have hh := congrArg (fun v : Finset (At I) => vᶜ) (hu Bᶜ hB he')
  simpa using hh

end KSTriad