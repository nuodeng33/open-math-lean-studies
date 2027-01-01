import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- One may choose a different reflection to inspect each coefficient
   of the same output tensor. -/
namespace KSPrice

variable {r k : ℕ} {I : Type} [DecidableEq I]

def count (a : I) (w : Fin k → I) : ℕ := ∑ j, if w j = a then 1 else 0

theorem oneLetter (a : I) (t : Fin r ↪ I) :
    (∑ i : Fin r, if a = t i then 1 else 0 : ℕ) ≤ 1 := by
  by_cases h : ∃ i, a = t i
  · obtain ⟨i,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hj
      exact ite_eq_right (fun he => hj (t.injective he).symm))]
    simp
  · rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (fun h' => h ⟨i,h'⟩))]
    omega

theorem totalCount (w : Fin k → I) (t : Fin r ↪ I) :
    (∑ i, count (t i) w) ≤ k := by
  unfold count
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => oneLetter (w j) t)
    _ = _ := by simp

theorem rare (hr : 0 < r) (w : Fin k → I) (t : Fin r ↪ I) :
    ∃ i, count (t i) w ≤ k/r := by
  by_contra h
  have he : (k/r + 1) * r ≤ k := by
    calc
      _ = ∑ _i : Fin r, (k/r+1) := by simp [mul_comm]
      _ ≤ ∑ i, count (t i) w :=
        Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h' => h ⟨i,h'⟩)))
      _ ≤ k := totalCount w t
  have hn := (Nat.le_div_iff_mul_le hr).mpr he
  omega

variable {K : Type} [CommRing K]

def entry (M : I → I → K) (w v : Fin k → I) : K := ∏ j, M (w j) (v j)

theorem entryCost (L : Subring K) (a : I) (q : K) (M : I → I → K)
    (h : ∀ x y, q ^ (if x = a then 1 else 0 : ℕ) * M x y ∈ L)
    (w v : Fin k → I) : q ^ count a w * entry M w v ∈ L := by
  have hp : (∏ j : Fin k, (q ^ (if w j = a then 1 else 0 : ℕ) * M (w j) (v j))) ∈ L :=
    L.prod_mem fun j _ => h (w j) (v j)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hp
  exact hp

variable [Fintype I]
def transform (M : I → I → K) (x : (Fin k → I) → K) (w : Fin k → I) : K :=
  ∑ v, entry M w v * x v

theorem outputCost (L : Subring K) (a : I) (q : K) (M : I → I → K)
    (h : ∀ x y, q ^ (if x = a then 1 else 0 : ℕ) * M x y ∈ L)
    (x : (Fin k → I) → K) (hx : ∀ v, x v ∈ L) (w : Fin k → I) :
    q ^ count a w * transform M x w ∈ L := by
  unfold transform
  rw [Finset.mul_sum]
  apply L.sum_mem
  intro v _
  rw [← mul_assoc]
  exact L.mul_mem (entryCost L a q M h w v) (hx v)

theorem common (L : Subring K) (hr : 0 < r) (t : Fin r ↪ I)
    (q : K) (hq : q ∈ L) (M : Fin r → I → I → K)
    (h : ∀ i x y, q ^ (if x = t i then 1 else 0 : ℕ) * M i x y ∈ L)
    (x : (Fin k → I) → K) (hx : ∀ v, x v ∈ L)
    (z : (Fin k → I) → K) (hz : ∀ i, transform (M i) x = z) (w : Fin k → I) :
    q^(k/r) * z w ∈ L := by
  obtain ⟨i,hi⟩ := rare hr w t
  have he := outputCost L (t i) q (M i) (h i) x hx w
  rw [hz i] at he
  rw [← Nat.sub_add_cancel hi,pow_add,mul_assoc]
  exact L.mul_mem (L.pow_mem hq _) he

end KSPrice