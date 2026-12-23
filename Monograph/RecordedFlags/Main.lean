module

public import RecordedFlags.Offers

@[expose] public section
namespace MultiplicationBudget.RecordedFlags
open CutRanks Variations Specialization LocalFlags ProjectiveSections Polynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {P : Route K} {D E : Finset ℕ} {i j n r a b z : ℕ}

def complete (P : Route K) (i n : ℕ) (O : ValuationSubring K) (D : Finset ℕ)
    (a b z : ℕ) : Prop :=
  z ∉ D ∧ a+b ∈ insert z D ∧
    ∃ (B : ValuationSubring K) (V : ℕ → Finset ℕ),
      Above O (P.freeze ⊤ i) B ∧ Rational B ∧ Preserves P i O B ∧
      ((operands P i B D a b ∧ degrees P i B a b) ∨
       (operands P i B D b a ∧ degrees P i B b a)) ∧
      V (i+1) = insert z D ∧ Trail P B (i+1) n V ∧
      ∀ j, i < j → j ≤ n → D ⊆ V j ∧ a+b ∈ V j

lemma Choice.complete_at (h : Choice P i O D a b z) (valid : P.Valid r n) (hi : i < n)
    (old : Record P i O D) : complete P i n O D a b z :=
  ⟨h.fresh,h.sum,h.realize valid hi old⟩

/-- After fixing the entire current record, select the ordinary
option, the split costs and the two lists of special offers.
Each offered pair has a lift with all past and future lines. -/
theorem recorded (valid : P.Valid r n) (hi : i < n) (rat : Rational O)
    (old : Record P i O D) :
    ∃ a b z p q : ℕ, Selection P i D a b z ∧ complete P i n O D a b z ∧
      charge D a b z+p+q ≤ P.loss ⊤ i ∧
      let A := positive D (threshold a b z)
      ∃ F ⊆ A, A.card ≤ F.card+p ∧ ∀ x ∈ F,
        ∃ G ⊆ A, A.card ≤ G.card+q ∧ ∀ y ∈ G, ∃ u, complete P i n O D x y u := by
  obtain ⟨a,b,z,p,q,le,step,budget,choices⟩ := branch valid hi rat old
  refine ⟨a.val,b.val,z,p,q,to_selection le step budget choices,
    step.complete_at valid hi old,budget,?_⟩
  obtain ⟨F,sub,count,first⟩ := choices
  obtain ⟨A,small,many,form⟩ := natural_rows sub count
  refine ⟨A,small,many,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := form _ hx
  obtain ⟨G,subset,size,second⟩ := first _ hj
  obtain ⟨H,below,room,items⟩ := natural_rows subset size
  refine ⟨H,below,room,?_⟩
  intro y hy
  obtain ⟨k,hk,rfl⟩ := items _ hy
  obtain ⟨u,chosen⟩ := second k hk
  exact ⟨u,chosen.complete_at valid hi old⟩

lemma complete.current (h : complete P i n O D a b z) (hi : i < n) :
    ∃ B, Preserves P i O B ∧ Rational B ∧
      reads P i B D a b ∧ Record P (i+1) B (insert z D) := by
  obtain ⟨_,_,B,V,_,rat,keep,lines,eq,trail,_⟩ := h
  exact ⟨B,keep,rat,lines.imp And.left And.left,eq ▸ trail.records _ le_rfl hi⟩

end
end MultiplicationBudget.RecordedFlags
