module

public import Variations.PairRows

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] {A B C : Finset ℕ} {x : ℕ → K[X]} {i n d M r : ℕ}
  {S T V : Space K} {p q : K[X]}

lemma low_product (K : Type) [Field K] (m n : ℕ) : low K m * low K n ≤ low K (m+n) :=
  Submodule.mul_le.mpr fun _ hp _ hq => mem_low.mpr (natDegree_mul_le.trans
    (Nat.add_le_add (mem_low.mp hp) (mem_low.mp hq)))

lemma multiply_left (sub : S ≤ T) : S*V ≤ T*V :=
  Submodule.mul_le.mpr fun _ hp _ hq => mul_mem_mul (sub hp) hq

def Room (r d : ℕ) (S : Space K) (p : K[X]) :=
  ∀ q : K[X], q ≠ 0 → q ∈ low K r → p*q ∉ S*low K r ⊔ low K d

lemma Room.mono (h : Room r d S p) (le : V ≤ S) : Room r d V p := by
  intro q nq hq mem
  exact h q nq hq ((sup_le_sup_right (multiply_left le) _) mem)

structure Anchors (r d : ℕ) (x : ℕ → K[X]) (A B : Finset ℕ) : Prop where
  sub : B ⊆ A
  separate : ∀ i ∈ B, Room r d (collect x (prior B i)) (x i)
  rejection : ∀ i ∈ A, i ∉ B → ∃ q : K[X], q ≠ 0 ∧ q ∈ low K r ∧
    x i*q ∈ collect x (prior B i)*low K r ⊔ low K d

theorem anchors (r d : ℕ) (x : ℕ → K[X]) (A : Finset ℕ) : ∃ B, Anchors r d x A B := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅,le_rfl,by simp,by simp⟩
  | @insert i A later ih =>
    obtain ⟨B,h⟩ := ih
    have lower : ∀ j ∈ B, j < i := fun j hj => later j (h.sub hj)
    by_cases hit : Room r d (collect x B) (x i)
    · refine ⟨insert i B,Finset.insert_subset_insert _ h.sub,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|mem
        · exact hit.mono (collect_subset _ fun k hk => (Finset.mem_insert.mp
            (Finset.mem_filter.mp hk).1).resolve_left (Finset.mem_filter.mp hk).2.ne)
        apply (h.separate j mem).mono
        apply collect_subset
        intro k hk
        obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hm).resolve_left
          (lt.trans (lower j mem)).ne,lt⟩
      intro j hj nj
      obtain ⟨ne,no⟩ := not_or.mp (mt Finset.mem_insert.mpr nj)
      obtain ⟨q,nq,hq,he⟩ := h.rejection j ((Finset.mem_insert.mp hj).resolve_left ne) no
      have inc := multiply_left (V := low K r)
        (collect_subset x (prior_subset (Finset.subset_insert i B) j))
      have le := sup_le_sup_right inc (low K d)
      exact ⟨q,nq,hq,le he⟩
    refine ⟨B,h.sub.trans (Finset.subset_insert ..),h.separate,?_⟩
    intro j hj no
    rcases Finset.mem_insert.mp hj with rfl|mem
    · rw [prior_all lower]
      unfold Room at hit
      push Not at hit
      exact hit
    exact h.rejection _ mem no

end
end MultiplicationBudget.Variations
