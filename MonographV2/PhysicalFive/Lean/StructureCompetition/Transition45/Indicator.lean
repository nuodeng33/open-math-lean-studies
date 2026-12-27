module

public import StructureCompetition.Transition45.Seven

/-! The number of visible labels is exactly the signed formula, constant in every chamber. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} {σ : Signs} {x : Shape} {W : P → Shape} {p : P}

theorem chamber.nonzero (h : chamber σ x) (i : Fin 4) : x i ≠ 0 := by
  have a := h i
  split at a
  · exact a.ne'
  exact a.ne

theorem chamber.positive (h : chamber σ x) (i : Fin 4) : 0 < x i ↔ σ i = true := by
  have a := h i
  cases he : σ i
  · simp [he] at a
    simp [not_lt_of_ge a.le]
  simpa [he] using a

theorem chamber.clear_all (h : chamber σ (W p)) : regularRegion (clear W) p := by
  rintro (i|i)
  · exact trivial
  exact h.nonzero _

theorem chamber.visible (h : chamber σ (W p)) : visibleCount (visible (active W)) p = bits σ := by
  have three (i : Fin 3) :
      visibleCount (active W (.inl (.inl i))) p = 1 := by
    change visibleCount (fun _ : P => fun _ : Unit => True) p = _
    simp [visible_const]
  have one (i : Unit) :
      visibleCount (active W (.inl (.inr i))) p = if σ 0 then 1 else 0 := by
    change visibleCount (fun q : P => fun _ : Unit => 0 < W q 0) p = _
    rw [visible_const]
    simp [h.positive 0]
  have two (i : Fin 3) :
      visibleCount (active W (.inr i)) p = 2*(if σ i.succ then 1 else 0) := by
    change visibleCount (fun q : P => fun _ : Bool => 0 < W q i.succ) p = _
    rw [visible_const]
    simp [h.positive i.succ]
  rw [visible_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [three,one,two,bits,Finset.mul_sum]
  simp

end
end StructureCompetition.Transition45
