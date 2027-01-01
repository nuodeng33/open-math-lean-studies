import TriadRanks
import TriadOpp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Once the products of the symplectic centers have imposed an even
    pairing within each rank, a top-degree restriction would force parity. -/

open Finset

namespace KSTriad

theorem paired_even {I : Type} [Fintype I] (a b : I → ℕ)
    {n : ℕ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, a i + b i < n)
    (hr : ∀ i, rankAt n (a i) = rankAt n (b i))
    (ht : ∑ i, (a i + b i) = n) :
    n % 2 = 0 := by
  have e : a = b := funext fun i => equal_length (ha i) (hb i) (hs i) (hr i)
  rw [e,sum_add_distrib] at ht
  omega

def Pairing (n q : ℕ) : Prop :=
  ∃ c : ℕ, q = 2 * c ∧ ∃ a b : Fin c → ℕ,
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ i, rankAt n (a i) = rankAt n (b i)) ∧
    (∑ i, (a i + b i)) = n

theorem paired_large {n q : ℕ} (hq : 3 ≤ q) (hp : Pairing n q) :
    n % 2 = 0 := by
  obtain ⟨c,hc,a,b,ha,hb,hr,ht⟩ := hp
  have hs (i : Fin c) : a i + b i < n := by
    have hi : i ∈ (univ : Finset (Fin c)) := mem_univ _
    have he := sum_erase_add (s := univ) (f := fun j => a j + b j) hi
    have hp' : 0 < ∑ j ∈ (univ.erase i), (a j + b j) := by
      have hn : (univ.erase i).Nonempty := by
        rw [← card_pos, card_erase_of_mem hi, card_univ, Fintype.card_fin]
        omega
      exact sum_pos (fun j _ => Nat.add_pos_left (ha j) _) hn
    omega
  exact paired_even a b ha hb hs hr ht

theorem block_dimension {n q d : ℕ} (hn : n % 2 = 1)
    (hq : 3 ≤ q) (h : q ≤ 2*d)
    (htop : q = 2*d → Pairing n q) : q+1 ≤ 2*d := by
  by_cases he : q = 2*d
  · have he' := paired_large hq (htop he)
    omega
  · omega

theorem section_dimension {n q d : ℕ} (h : q-1 ≤ 2*d)
    (htop : q-1 = 2*d → Pairing n q) : q ≤ 2*d := by
  by_contra hn
  obtain ⟨c,hc,_⟩ := htop (by omega)
  omega

theorem geometric_87 {q d : ℕ} (hq : 3 ≤ q) (h : q ≤ 2*d)
    (htop : q = 2*d → Pairing 87 q) : q+1 ≤ 2*d :=
  block_dimension (by decide : 87 % 2 = 1) hq h htop

end KSTriad