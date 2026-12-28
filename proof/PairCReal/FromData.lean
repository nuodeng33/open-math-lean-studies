module

public import PairCReal.Split

/-! PAIR-CHARTS. A square in the recovered coordinates actually builds one five-product program for both readouts. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma rec_rows (p : Base) (a : Aux) (b : ℝ) (N : Six) :
    completed (record p a b N) =
    core p (a 0) + remainderRows p (a 1) (a 2) (-p 4*b) (-p 7*b) (restore p a b N) :=
  rfl

lemma recovered_low (p : Base) (a : Aux) (b : ℝ) (x : Four) :
    plus p (sums p a b) x * minus p (sums p a b) x -
        completed (record p a b (q p x)) ∈ V p := by
  have hr := (V p).add_mem (cMul b (cross_mem p))
    (cMul ((4:ℝ)⁻¹) ((V p).sub_mem (square_mem p (sums p a b)) (square_mem p x)))
  rw [rec_rows,core,remainderRows,plus,minus,difference_product,sums_operand,
    restore,basis_combine]
  simp only [map_neg,map_mul]
  rw [sums_operand] at hr
  convert hr using 1
  ring

lemma Fits.realized (h : Fits y P D) (hy : y ∈ regular) : Pair12 P D := by
  obtain ⟨⟨b,hb,x,hx⟩,hn⟩ := hy
  have hm := recovered_low y.1 y.2.1 b x
  rw [hx,record_id hb] at hm
  let Q := sums y.1 y.2.1 b
  let f := plus y.1 Q x
  let g := minus y.1 Q x
  refine ⟨V y.1,V_grow y.1 hn,f,plus_mem y.1 Q x,g,minus_mem y.1 Q x,(plus_head y.1 Q x).degree,
    (minus_head y.1 Q x).degree,?_,?_⟩
  · have he : P-f*g ∈ V y.1 := by
      simpa [f,g,Q] using (V y.1).sub_mem h.1 hm
    simpa using (addRow (V y.1) (f*g)).add_mem (oldRow he) (newRow _ _)
  have hd : D ∈ U y.1 :=
    by simpa using (U y.1).add_mem (E_le_U y.1 h.2) (H_mem y.1)
  exact oldRow (U_le_V y.1 hd)

end
end MultiplicationBudget.PairCReal
