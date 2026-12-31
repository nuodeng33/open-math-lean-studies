import MatchSlot

noncomputable section

namespace PairLattice

variable {ι F V : Type*} [Fintype ι] [LinearOrder ι] [Field F]
    {h : V → F} {b : V → V → F}

structure Dictionary (h : V → F) (b : V → V → F) where
  f : V
  slot : Fin 10 → Bool → V
  fixed : h f ≠ 0
  zero : ∀ i u, h (slot i u) = 0
  cross : ∀ i j u v, b (slot i u) (slot j v) ≠ 0 → i=j
  pair : ∀ i, b (slot i false) (slot i true) ≠ 0

theorem test (d : Dictionary h b) (n : Fintype.card ι ≤ 20) (q : Match ι) :
    ∃ x, Test h b x q := by
  obtain ⟨w⟩ := label q n
  let x : ι → V := fun i => if hi : q.val i ≠ i then
    d.slot (w (index (p:=q) i hi)) (decide (q.val i < i)) else d.f
  refine ⟨x,?_,?_,?_⟩
  · intro i hi
    simpa [x,hi] using d.fixed
  · intro i hi
    simp only [x,dite_eq_left hi]
    exact d.zero _ _
  · intro i j hlt hi hj
    simp only [x,dite_eq_left hi,dite_eq_left hj]
    constructor
    · intro ne
      apply (pair_eq hi hj hlt).mp
      exact w.injective (d.cross _ _ _ _ ne)
    · intro eq
      rw [← (pair_eq hi hj hlt).mpr eq]
      have hn : ¬ q.val i < i := by rw [eq]; exact not_lt_of_ge hlt.le
      have ht : q.val j < j := by rw [←eq,q.property,eq]; exact hlt
      simp only [decide_eq_false hn,decide_eq_true ht]
      exact d.pair _

end PairLattice
