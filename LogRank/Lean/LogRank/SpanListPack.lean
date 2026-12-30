module

public import LogRank.SpanListSimplex

/-! Resistance to deletion gives disjoint small representations
on the original column indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem pack {u : Y → E} {c : E} {V : Finset Y}
    (hk : finrank ℝ E < k)
    (h : ∀ D : Finset Y, D.card < m*k → c ∈ hull u (V \ D)) :
    ∃ A : Fin m → Finset Y, (∀ j, A j ⊆ V ∧ (A j).card ≤ k ∧ Represents u c (A j) k) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨B,hB,he⟩ := ih (fun D hd => h D (hd.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ n))))
    let D := univ.biUnion B
    have hd : D.card < (n+1)*k := by
      have hh : D.card ≤ n*k := (card_biUnion_le_card_mul _ _ _
        (fun i _ => (hB i).2.1)).trans_eq (by rw [card_univ,Fintype.card_fin])
      rw [add_mul,one_mul]
      omega
    obtain ⟨T,hT,ht,hp⟩ := simplex (h D hd) hk
    have hx (j : Fin n) : Disjoint T (B j) := by
      apply disjoint_left.mpr
      intro y hy hj
      exact (mem_sdiff.mp (hT hy)).2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    refine ⟨Fin.cons T B,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using
          (show T ⊆ V ∧ T.card ≤ k ∧ Represents u c T k from ⟨hT.trans sdiff_subset,ht,hp⟩)
      | succ j => simpa only [Fin.cons_succ] using hB j
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun h => (h rfl).elim
    · exact fun _ => hx _
    · exact fun _ => (hx _).symm
    exact fun h' => he _ _ (fun hh => h' (congrArg Fin.succ hh))

end LogRank.SpanList
