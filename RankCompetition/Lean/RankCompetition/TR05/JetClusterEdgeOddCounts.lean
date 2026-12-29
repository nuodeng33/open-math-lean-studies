module

public import RankCompetition.TR05.JetClusterEdgeOddData

/-!
The low rows form an initial segment, and the main secondary blocks use
each row in the receiving interval exactly once.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows

variable {A q s : ℕ} (c : Rows A q s)

private theorem count {l : ℕ} (hl : l ≤ A) :
    (∑ i : Fin A, if i.val < l then 1 else 0) = l := by
  let e : {i : Fin A // i.val < l} ≃ Fin l :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨i.castLE hl,i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  rw [← sum_filter]
  simpa using h

theorem total_size : (∑ i, c.size i) = A*q+s := by
  have h (i : Fin A) : c.size i + (if i.val < c.l then 1 else 0) = q+1 := by
    unfold size
    split <;> omega
  have := c.sum
  have he := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,count (by omega : c.l ≤ A)] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_add,mul_one] at he
  omega

theorem sent : (∑ i, if c.sends i then 1 else 0) = s-c.l := by
  have := c.sum
  have := c.short
  have h (i : Fin A) : (if i.val < s then 1 else 0) =
      (if i.val < c.l then 1 else 0) + (if c.sends i then 1 else 0) := by
    unfold sends
    split_ifs <;> omega
  have he := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,count (by omega : c.l ≤ A),count (by omega : s ≤ A)] at he
  omega

theorem common_count (j : Fin A) (x : ℕ) :
    (∑ i, if c.sends i ∧ c.shared = j then x else 0) =
      if j=c.shared then x*(s-c.l) else 0 := by
  by_cases hj : j=c.shared
  · subst j
    rw [ite_eq_left rfl,← c.sent,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c.sends i <;> simp [hi]
  · simp [hj,Ne.symm hj]

theorem target_count (j : Fin A) (x : ℕ) :
    (∑ i, if c.sends i ∧ c.target i = j then x else 0) =
      if c.receives j then x else 0 := by
  have := c.sum
  have := c.low
  unfold receives
  split
  · rename_i hj
    let i : Fin A := ⟨j.val+c.l-1,by omega⟩
    have ht : c.sends i ∧ c.target i = j := by
      simp only [sends,target,i,Fin.ext_iff]
      omega
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left ht]
    intro u _ hu
    apply ite_eq_right
    simp only [sends,target,Fin.ext_iff]
    intro h
    apply hu
    apply Fin.ext
    dsimp [i]
    omega
  · apply sum_eq_zero
    intro i _
    apply ite_eq_right
    simp only [sends,target,Fin.ext_iff]
    omega

end RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows
