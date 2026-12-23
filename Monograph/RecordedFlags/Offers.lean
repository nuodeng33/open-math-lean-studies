module

public import RecordedFlags.Choice

@[expose] public section
namespace MultiplicationBudget.RecordedFlags
open CutRanks Variations Specialization LocalFlags ProjectiveSections Polynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {P : Route K} {D E : Finset ℕ} {i j n r a b z : ℕ}

def permits (P : Route K) (i : ℕ) (O : ValuationSubring K) (D : Finset ℕ) (x y : D) :=
  ∃ z, Choice P i O D x.val y.val z

/-- Both the ordinary branch and the alternate branch lift
above the specified prefix O. -/
theorem branch (valid : P.Valid r n) (hi : i < n) (rat : Rational O)
    (record : Record P i O D) :
    ∃ (x y : D) (z p q : ℕ), y.val ≤ x.val ∧ Choice P i O D x.val y.val z ∧
      charge D x.val y.val z + p + q ≤ P.loss ⊤ i ∧
      Offers D (threshold x.val y.val z) p q (permits P i O D) := by
  obtain ⟨v,tab,fixed⟩ := record
  have old : Record P i O D := ⟨v,tab,fixed⟩
  obtain ⟨B,e,rB,x,y,lx,ly,E,sub,sum,next,rank⟩ :=
    ordinary_pair valid hi rat tab fixed
  have := rB.characteristic
  obtain ⟨z,new,rfl⟩ := record_insert valid hi old next sub
  have step : Choice P i O D x.val y.val z :=
    ⟨new,sum,B,e,rB,Or.inl ⟨⟨x,rfl,lx⟩,⟨y,rfl,ly⟩⟩,next⟩
  obtain ⟨w,T,_⟩ := next
  have gt := valid.gate i hi
  have prod : P.f i*P.g i ∈ P.V (i+1) := valid.product_mem (Nat.lt_succ_self i) hi
  have data := specializes e tab fixed gt.left gt.right
    (valid.mono (Nat.le_succ i) hi) prod lx ly T
  have first := normalized_read (e.table tab fixed) gt.left lx
  have second := normalized_read (e.table tab fixed) gt.right ly
  rw [←first,←second] at rank
  have use (u t : D) (p : Paired ⊤ (relative e) (reduction lx) (reduction ly) u t) :
      permits P i O D u t :=
    from_pair valid hi rat old (paired_up e lx ly p)
  rcases le_total y.val x.val with le|le
  · refine ⟨x,y,z,_,_,le,step,data.account rank,(data.pairs le).mono ?_⟩
    intro u t pa
    rw [first,second] at pa
    exact use u t pa
  rw [joint_swap] at rank
  refine ⟨y,x,z,_,_,le,step.swap,data.swap.account rank,(data.swap.pairs le).mono ?_⟩
  intro u t pa
  rw [first,second] at pa
  obtain ⟨C,c,hu,ht⟩ := pa
  obtain ⟨v,hv⟩ := use t u ⟨C,c,ht,hu⟩
  exact ⟨v,hv.swap⟩

lemma to_selection {x y : D} {p q : ℕ}
    (le : y.val ≤ x.val) (step : Choice P i O D x.val y.val z)
    (paid : charge D x.val y.val z+p+q ≤ P.loss ⊤ i)
    (alt : Offers D (threshold x.val y.val z) p q (permits P i O D)) :
    Selection P i D x.val y.val z := by
  obtain ⟨B,_,rat,_,rec⟩ := step.next
  refine ⟨x.property,y.property,le,step.fresh,step.sum,⟨B,rat,rec⟩,
    p,q,paid,alt.mono ?_⟩
  rintro u t ⟨_,branch⟩
  exact branch.possible

end
end MultiplicationBudget.RecordedFlags
