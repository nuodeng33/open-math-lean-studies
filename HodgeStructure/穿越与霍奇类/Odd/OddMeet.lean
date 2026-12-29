import OddWin

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ}

theorem simultaneous {D C L : Row n} {E : ℝ}
    (hd : EvenRow D) (hc : OddRow C) (hl : OddRow L)
    (hb : ∀ x ∈ board n, ∃ i, D i x ≤ E)
    (ht : ∀ x ∈ board n, ∀ i, L i x = 0 → D i x ≤ E → D i x = E ∧ C i x ≠ 0) :
    ∃ x ∈ board n, ∀ i, L i x = 0 ∧ D i x = E ∧ 0 < C i x * C 0 x := by
  obtain ⟨x,hx,hz,he⟩ := intersect L (adjusted D C) hl (oddAdjusted hd hc)
  have v := allWinners (hb x hx) (fun i => ht x hx i (hz i)) he
  exact ⟨x,hx,fun i => ⟨hz i,v i⟩⟩

theorem oriented {D C L : Row n} {E : ℝ}
    (hd : EvenRow D) (hc : OddRow C) (hl : OddRow L)
    (hb : ∀ x ∈ board n, ∃ i, D i x ≤ E)
    (ht : ∀ x ∈ board n, ∀ i, L i x = 0 → D i x ≤ E → D i x = E ∧ C i x ≠ 0) :
    ∃ x ∈ board n, ∀ i, L i x = 0 ∧ D i x = E ∧ 0 < C i x := by
  obtain ⟨x,hx,h⟩ := simultaneous hd hc hl hb ht
  rcases le_or_gt 0 (C 0 x) with e|e
  · exact ⟨x,hx,fun i => ⟨(h i).1,(h i).2.1,pos_of_mul_pos_left (h i).2.2 e⟩⟩
  refine ⟨-x,antipode hx,?_⟩
  intro i
  rw [hl.odd _ _ hx,hd.even _ _ hx,hc.odd _ _ hx,(h i).1,neg_zero]
  refine ⟨rfl,(h i).2.1,?_⟩
  exact neg_pos.mpr (lt_of_not_ge fun h' =>
    (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h' e.le)) (h i).2.2)

end OddCube
