module

public import RankCompetition.NR01.TransferGraphPeel

/-! A symmetric coupling with zero diagonal. At a leaf of the
graph induction the principal submatrix is a union of weighted
triangles. Its nullspace is trivial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer

structure Coupling (I : Type*) where
  q : Matrix I I ℝ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0
  nn : ∀ i j, 0 ≤ q i j

namespace Coupling
open Conflicts

variable {I : Type*} [Fintype I] [DecidableEq I] (Q : Coupling I)
  {s : Finset I}

def graph : Conflicts I where
  near i := univ.filter fun j => i = j ∨ Q.q i j ≠ 0
  refl i := by simp
  symm := by
    intro i j h
    rcases (mem_filter.mp h).2 with he|he
    · exact mem_filter.mpr ⟨mem_univ _,Or.inl he.symm⟩
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (by rw [Q.symm];exact he)⟩

def block (s : Finset I) : Matrix s s ℝ := Q.q.submatrix Subtype.val Subtype.val

lemma row_zero (u : s → ℝ) (hu : (Q.block s) *ᵥ u = 0) (i j k : s)
    (hj : j ≠ k) (he : Q.graph.neighbors s i.val = {i.val,j.val,k.val}) :
    Q.q i.val j.val * u j + Q.q i.val k.val * u k = 0 := by
  have hh : ∑ l : s, Q.q i.val l.val * u l = 0 := congrFun hu i
  have hm : ∑ l ∈ ({j,k} : Finset s), Q.q i.val l.val * u l =
      ∑ l : s, Q.q i.val l.val * u l := by
    refine sum_subset (subset_univ _) ?_
    intro l _ hl
    suffices hz : Q.q i.val l.val = 0 by rw [hz,zero_mul]
    by_contra hz
    have ht : l.val ∈ Q.graph.neighbors s i.val :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr hz⟩,l.property⟩
    rw [he] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with ht|ht|ht
    · rw [ht,Q.diag] at hz
      contradiction
    · exact hl (mem_insert.mpr (Or.inl (Subtype.ext ht)))
    exact hl (mem_insert.mpr (Or.inr (mem_singleton.mpr (Subtype.ext ht))))
  rw [← hm,sum_pair hj] at hh
  exact hh

lemma null_entry (hs : ∀ i ∈ s, Q.graph.settled s i) (u : s → ℝ)
    (hu : (Q.block s) *ᵥ u = 0) (i : s) : u i = 0 := by
  obtain ⟨a,b,hia,hib,hab,he⟩ := pair_of_three i.property (hs _ i.property).1
  have ha : a ∈ Q.graph.neighbors s i.val := by rw [he];simp
  have hb : b ∈ Q.graph.neighbors s i.val := by rw [he];simp
  let j : s := ⟨a,Q.graph.neighbors_sub _ _ ha⟩
  let k : s := ⟨b,Q.graph.neighbors_sub _ _ hb⟩
  have ha' := ((mem_filter.mp (mem_inter.mp ha).1).2.resolve_left hia)
  have hb' := ((mem_filter.mp (mem_inter.mp hb).1).2.resolve_left hib)
  have h₁ := Q.row_zero u hu i j k (fun h => hab (congrArg Subtype.val h)) he
  have h₂ := Q.row_zero u hu j i k (fun h => hib (congrArg Subtype.val h))
    (by rw [(hs _ i.property).2 a ha,he];exact Finset.insert_comm _ _ _)
  have h₃ := Q.row_zero u hu k i j (fun h => hia (congrArg Subtype.val h))
    (by rw [(hs _ i.property).2 b hb,he];exact by ext; simp [j,k];tauto)
  rw [Q.symm j.val i.val] at h₂
  rw [Q.symm k.val i.val,Q.symm k.val j.val] at h₃
  apply mul_left_cancel₀ (show 2 * Q.q i.val j.val * Q.q i.val k.val ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) ha') hb')
  rw [mul_zero]
  linear_combination Q.q i.val k.val * h₂ + Q.q i.val j.val * h₃ - Q.q j.val k.val * h₁

lemma full (hs : ∀ i ∈ s, Q.graph.settled s i) :
    (Q.block s).rank = Fintype.card s := by
  have hinj : Function.Injective (Q.block s).mulVecLin := by
    intro u v h
    apply sub_eq_zero.mp
    funext i
    exact Q.null_entry hs (u-v) (by rw [Matrix.mulVec_sub];exact sub_eq_zero.mpr h) i
  rw [← Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_of_inj hinj,finrank_pi]

end Coupling
end RankCompetition.NR01.Transfer
