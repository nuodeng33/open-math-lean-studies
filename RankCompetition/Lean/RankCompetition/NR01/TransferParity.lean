module

public import RankCompetition.NR01.TransferBlocks

/-! With an odd number of erased active labels, the two powers of two
in the counting argument cannot agree. Keep the integer saving. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype V] {A : V → Finset I}

lemma pow_balance {a b k : ℕ} (h : a+b = 2*k+1) : 3*2^k ≤ 2^a + 2^b := by
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm]
    exact this (by omega) (by omega)
  by_cases he : a = k
  · rw [he,show b = k+1 by omega,pow_succ]
    omega
  have h₁ := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show k+2 ≤ b by omega)
  rw [pow_add] at h₁
  exact le_trans (by linarith only [h₁,Nat.zero_le (2^k)] : 3*2^k ≤ 2^b)
    (Nat.le_add_left _ _)

theorem Reversible.odd_count (h : Reversible A) (t : Finset I) {d : ℕ}
    (hd : ∀ x, (A x ∩ t).card = d) (ho : d%2 = 1) :
    9 * Fintype.card V ^ 2 * 2^d ≤ 8 * (codes A t).card ^ 2 := by
  obtain ⟨P,hs,h₁,h₂⟩ := h
  let k := d/2
  have he : d = 2*k+1 := by unfold k; omega
  let Q := fun x => A x \ P x
  have hq (x) : Q x ⊆ A x := sdiff_subset
  have h₀ (x) : A x \ Q x = P x := by
    ext i
    simp only [Q,mem_sdiff]
    exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,
      fun h => ⟨hs x h,fun hn => hn.2 h⟩⟩
  have hp := Identifies.count (P := Q) h₂ t hq
  simp_rw [h₀] at hp
  have hj := h₁.count t hs
  have hb (x) : 3*2^k ≤ (2:ℕ)^(P x ∩ t).card + 2^((A x \ P x) ∩ t).card := by
    have eq : (A x \ P x) ∩ t = (A x ∩ t) \ (P x ∩ t) := by
      ext i
      simp only [mem_inter,mem_sdiff]
      tauto
    have sub := inter_subset_inter (hs x) (Subset.refl t)
    apply pow_balance
    rw [eq,card_sdiff_of_subset sub, Nat.add_sub_of_le (card_le_card sub),hd x,he]
  have hg := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at hg
  have hu : Fintype.card V * (3*2^k) ≤ 2 * (codes A t).card := by omega
  have ht := Nat.pow_le_pow_left hu 2
  rw [he,pow_succ (2:ℕ) (2*k),mul_comm 2 k,pow_mul]
  linarith only [ht]

lemma odd_tax {m : ℕ} (h : m ≠ 3) (ho : m%2 = 1) : 9*m^2 ≤ 8*2^m := by
  by_cases hb : m < 5
  · interval_cases m <;> norm_num at *
  have he : 5 ≤ m := by omega
  clear h hb ho
  induction m, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

lemma same_sum_mod {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ s, f i %2 = g i %2) :
    (∑ i ∈ s, f i)%2 = (∑ i ∈ s, g i)%2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := h a (by simp)
    have hs := ih (fun i hi => h i (by simp [hi]))
    rw [sum_insert ha,sum_insert ha]
    omega

end RankCompetition.NR01.Transfer
