module

public import Histories.Witness

/-! Degree 32 in the original six-product model. A tagged statement, not a claim of global density. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32 Classify32
noncomputable section


variable {h : History} {p : Poly}

/-- An exact-degree program with at most six gates reaches a row of
the strict table, reduces to five doublings, repeats one of five heights,
or moves an unequal pair to a discarded row. -/
theorem exhaustion (pr : Tagged h p) (len : h.length≤6) :
    h∈catalogue ∨ Five p ∨
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j≤5 ∧ h=duplicate i j ∧
      Tagged (duplicate i i) p) ∨
    (∃ j k a b : ℕ, k < j ∧ j≤5 ∧ a < b ∧ b=2^k ∧ h=delayed j a b ∧
      delayed k a b ∈ catalogue ∧ delayed k a b ∉ mainLabels ∧ Tagged (delayed k a b) p) := by
  rcases alternatives pr len with ok|five|⟨j,a,b,hj,pos,_,small,rfl⟩
  · exact .inl ok
  · exact .inr (.inl five)
  rcases delayed_forms hj pos small pr.1 with ⟨i,hi,ij,rfl,rfl,ad⟩|⟨k,kj,lt,bk,m,out,ad⟩
  · exact .inr (.inr (.inl ⟨i,j,hi,ij,hj,rfl,ad,pr.2⟩))
  · exact .inr (.inr (.inr ⟨j,k,a,b,kj,hj,lt,bk,rfl,m,out,ad,pr.2⟩))

theorem exact_main_bound (s : Shape) :
    Covered 33 (Tagged (labels s)) ∧ ∀ k < 33, ¬Covered k (Tagged (labels s)) := by
  have mem : (labels s,33) ∈ table := by cases s <;> decide
  refine ⟨strict_parameters mem,?_⟩
  intro k lt small
  have nz : (interior (closure (image (labels s)))).Nonempty :=
    (labelled_interior s).mono (interior_mono subset_closure)
  exact nz.ne_empty (small.no_interior lt)

/-- All excluded labels obey the same nonzero polynomial relation.
The three remaining labels coincide individually with the raw real
wire images on the nonzero-leading-coefficient locus. -/
theorem classification :
    (∀ h : History, h.length ≤ 6 →
      ((interior (programImage h)).Nonempty ↔ ∃ s, h=labels s)) ∧
    (∀ s, programImage (labels s)=exactWireImage s) ∧
    Covered 32 Excluded ∧ interior (closure (outputs Excluded)) = ∅ ∧
    (∃ q : MvPolynomial (Fin 33) ℝ, q ≠ 0 ∧
      ∀ l : Program, l.length ≤ 6 → history l ∉ mainLabels →
      ∀ p, Evaluates l p → p.natDegree=32 → MvPolynomial.eval (vector p) q = 0) ∧
    Upper.coefficientOutputs 32 = dominantOutputs ∪ outputs Excluded :=
  ⟨fun _ len => (program_classification len).1.trans mainLabels_iff,
   fun s => (programImage_eq _).trans (image_eq_wire s),excluded_cover,excluded_no_interior,
   program_obstruction,labelled_output_decomposition⟩

end
end MultiplicationBudget.Histories
