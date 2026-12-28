module

public import Specialization.Pivot

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {v : ℕ → K[X]} {i j : ℕ} {p q : K[X]} {S : Directions K}

def expand (v : ℕ → K[X]) (j : ℕ) (q : K[X]) (i : ℕ) :=
  if i=j then q else v i - (v i).coeff j • q

lemma Next.preserve (next : Next O S V p D j q) (h : Table O V D v)
    (hi : i ∈ D) : VanishAbove O (v i-(v i).coeff j • q) i := by
  intro k lt
  rw [coeff_sub,smul_eq_C_mul,coeff_C_mul]
  apply O.nonunits.sub_mem (h.smaller _ hi _ lt)
  rcases lt_or_ge i j with lower|higher
  · exact small_right (h.smaller _ hi _ lower) (next.reduced.integral k)
  exact small_mul (h.integral _ hi _) (next.reduced.high _ (higher.trans_lt lt))

lemma Next.expanded (next : Next O S V p D j q) (h : Table O V D v)
    (stable : StableRows S D v) (fresh : p ∉ V) :
    Table O (adjoin V p) (insert j D) (expand v j q) ∧
      StableRows S (insert j D) (expand v j q) := by
  have finite := h.finite
  have new : ∀ i ∈ D, i ≠ j := fun _ hi eq => next.new (eq ▸ hi)
  have fin := (one_column p).finite
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold adjoin
    infer_instance
  · rw [adjoin_rank fresh,h.dim,Finset.card_insert_of_notMem next.new]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|old
    · rw [expand,ite_eq_left rfl];exact next.mem
    rw [expand,ite_eq_right (new _ old)]
    exact (adjoin V p).sub_mem (old_mem (h.inside i old)) ((adjoin V p).smul_mem _ next.mem)
  · intro i hi k hk
    rcases Finset.mem_insert.mp hi with rfl|old
    · rw [expand,ite_eq_left rfl]
      rcases Finset.mem_insert.mp hk with rfl|hit
      · rw [ite_eq_left rfl,next.unit]
      rw [ite_eq_right (new _ hit).symm,next.erased _ hit]
    rw [expand,ite_eq_right (new _ old),coeff_sub,smul_eq_C_mul,coeff_C_mul]
    rcases Finset.mem_insert.mp hk with rfl|hit
    · rw [next.unit,mul_one,sub_self,ite_eq_right (new _ old)]
    rw [next.erased _ hit,mul_zero,sub_zero,h.row _ old _ hit]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|old
    · rw [expand,ite_eq_left rfl];exact next.reduced.integral
    rw [expand,ite_eq_right (new _ old)]
    exact (h.integral _ old).sub (next.reduced.integral.scale (h.integral _ old _))
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|old
    · rw [expand,ite_eq_left rfl];exact next.reduced.high
    rw [expand,ite_eq_right (new _ old)]
    exact next.preserve h old
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|old
  · rw [expand,ite_eq_left rfl];exact next.still
  rw [expand,ite_eq_right (new _ old)]
  exact (stable _ old).sub (next.still.scale ((stable _ old).coeff j))

theorem Table.enlarge (h : Table O V D v) (stable : StableRows S D v) (fresh : p ∉ V)
    (still : Still S p) :
    ∃ E w, D ⊆ E ∧ Table O (adjoin V p) E w ∧ StableRows S E w := by
  obtain ⟨j,q,next⟩ := h.next stable still fresh
  exact ⟨_,_,Finset.subset_insert ..,next.expanded h stable fresh⟩

end
end MultiplicationBudget.Specialization
