module

public import RecordedFlags.Continuation

@[expose] public section
namespace MultiplicationBudget.RecordedFlags
open CutRanks Variations Specialization LocalFlags ProjectiveSections Polynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {P : Route K} {D E : Finset ℕ} {i j n r a b z : ℕ}

/-- One chosen product pair at a given prefix. Its sum may
already belong to the old pivot set. -/
structure Choice (P : Route K) (i : ℕ) (O : ValuationSubring K)
    (D : Finset ℕ) (a b z : ℕ) : Prop where
  fresh : z ∉ D
  sum : a+b ∈ insert z D
  next : ∃ B, Above O (P.freeze ⊤ i) B ∧ Rational B ∧
    reads P i B D a b ∧ Record P (i+1) B (insert z D)

lemma Choice.swap (h : Choice P i O D a b z) : Choice P i O D b a z := by
  obtain ⟨B,e,rat,lines,rec⟩ := h.next
  exact ⟨h.fresh,by rw [add_comm];exact h.sum,B,e,rat,lines.symm,rec⟩

lemma Choice.possible {x y : D} (h : Choice P i O D x.val y.val z) :
    LocalFlags.possible P i D x y := by
  obtain ⟨B,_,rat,_,rec⟩ := h.next
  exact ⟨insert z D,subset_insert ..,⟨B,rat,rec⟩,h.sum⟩

lemma from_pair (valid : P.Valid r n) (hi : i < n) (rat : Rational O)
    (record : Record P i O D) {x y : D}
    (chosen : Paired O (P.freeze ⊤ i) (coordinates D (P.f i)) (coordinates D (P.g i)) x y) :
    ∃ z, Choice P i O D x.val y.val z := by
  obtain ⟨B,ext,first,second⟩ := chosen
  obtain ⟨_,tab,fixed⟩ := record
  obtain ⟨E,sub,next,sum⟩ := operations valid hi (ext.table tab fixed) fixed first second
  obtain ⟨z,hz,rfl⟩ := record_insert valid hi (show Record P i O D from ⟨_,tab,fixed⟩) next sub
  exact ⟨z,hz,sum,B,ext,rat.preserve ext,Or.inl ⟨⟨x,rfl,first⟩,⟨y,rfl,second⟩⟩,next⟩

def degrees (P : Route K) (i : ℕ) (B : ValuationSubring K) (a b : ℕ) : Prop :=
  Degree B (normalize (P.f i) a) a ∧ Degree B (normalize (P.g i) b) b

lemma operands.degree (h : operands P i B D a b) (valid : P.Valid r n) (hi : i < n)
    (old : Record P i B D) : degrees P i B a b :=
  ⟨h.1.degree old (valid.gate i hi).left,h.2.degree old (valid.gate i hi).right⟩

/-- The same ring realizes the specified pair, respects every
earlier record, and supports one entire suffix of the circuit. -/
theorem Choice.realize (h : Choice P i O D a b z) (valid : P.Valid r n) (hi : i < n)
    (old : Record P i O D) :
    ∃ B V, Above O (P.freeze ⊤ i) B ∧ Rational B ∧ Preserves P i O B ∧
      ((operands P i B D a b ∧ degrees P i B a b) ∨
       (operands P i B D b a ∧ degrees P i B b a)) ∧
      V (i+1) = insert z D ∧ Trail P B (i+1) n V ∧
      ∀ j, i < j → j ≤ n → D ⊆ V j ∧ a+b ∈ V j := by
  obtain ⟨B,e,rat,lines,next⟩ := h.next
  obtain ⟨V,eq,trail⟩ := continuation valid hi next
  have kept := preserves e
  have past := kept.tables i le_rfl D old
  refine ⟨B,V,e,rat,kept,lines.imp (fun p => ⟨p,p.degree valid hi past⟩)
    (fun p => ⟨p,p.degree valid hi past⟩),eq,trail,?_⟩
  intro k low high
  have sub := trail.mono (j := i+1) le_rfl low high
  rw [eq] at sub
  exact ⟨(subset_insert z D).trans sub,sub h.sum⟩

end
end MultiplicationBudget.RecordedFlags
