module

public import RankCompetition.TR05.JetClusterMidEvenSource
public import RankCompetition.TR05.JetClusterMidEvenItem

/-! Summing over the source rows counts every block and every position once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem rows_sum (v : ℕ → ℕ) :
    (∑ e, (G.batches e).count * v (G.batches e).n) =
    ∑ i, fromRow G.batches i (fun z => v z.n) := by
  unfold fromRow
  rw [sum_comm]
  simp

include G in
theorem total_size : (∑ i : Fin A, size q s i) = A*q+s := by
  have he (i : Fin A) :
      size q s i = q + ∑ j : Fin s, if G.high j=i then 1 else 0 := by
    simp only [Fin.ext_iff,high]
    by_cases hi : s ≤ i.val ∧ i.val < 2*s
    · let j : Fin s := ⟨i.val-s,by omega⟩
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · simp [j,size,hi,show s+(i.val-s)=i.val by omega]
      intro l _ hl
      have hne : s+l.val ≠ i.val := by
        intro he
        apply hl
        apply Fin.ext
        dsimp only [j]
        omega
      rw [ite_eq_right hne]
    have hn (j : Fin s) : s+j.val ≠ i.val := by omega
    simp [size,hi,hn]
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_comm]
  simp

theorem mass : (∑ e, (G.batches e).count * (G.batches e).n) = A*q+s := by
  refine (G.rows_sum id).trans ?_
  simp only [id_eq,G.source,G.total_size]

theorem multiple : ∃ e, 0 < (G.batches e).count ∧ 1 < (G.batches e).n := by
  let i : Fin s := ⟨0,G.h.pos⟩
  by_cases h : 0 < G.p.e
  · exact ⟨.inr (.inl (i,1)),h,show 1<3 by decide⟩
  have hw : ∃ j, 0 < G.p.w j := by
    by_contra! hn
    have ht := G.p.part
    have hu : (∑ j, G.p.w j) = 0 := sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hn j)
    omega
  obtain ⟨j,hj⟩ := hw
  exact ⟨.inl ((i,j),2),hj,show 1<3 by decide⟩

theorem fewer : (∑ e, (G.batches e).count) < A*q+s := by
  rw [← G.mass]
  apply sum_lt_sum
  · intro e _
    by_cases h : 0 < (G.batches e).count
    · exact Nat.le_mul_of_pos_right _ (G.shape e h).1
    omega
  obtain ⟨e,hp,hn⟩ := G.multiple
  exact ⟨e,mem_univ _,by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hn hp⟩

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
