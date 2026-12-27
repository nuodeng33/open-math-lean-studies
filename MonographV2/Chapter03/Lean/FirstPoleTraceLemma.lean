import FirstPoleVisible
import FirstPoleTheta

/-! Transport the alternatives to the actual twelfth-degree
factor, keeping the original constant and the two low shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem ordinary_chart_rows (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hc0 : A.valuation (origInput x.val).c≤1)
    (ex : escapes A.valuation x) {ω : K} (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x) :
    let T := AffineB.twelfth x.val
    let Y := AffineB.F x.val
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    let l := view A ω (lOf Y T)
    let p := view A ω (pOf Y T)
    (l 6=0 ∧ l 5=0 ∧ l 3=p 11) ∨
    (v 3=v 6*k 1+v 5*k 2-
        2*k 2*k 1 ∧
     l 3=k 2*l 5+k 1*l 6 ∧
     ((v 6=2*k 2 ∧ v 5=2*k 1) ∨
      ∃ t : ResidueField A, l 6=t*(v 6-2*k 2) ∧
        l 5=t*(v 5-2*k 1))) := by
  let w := origInput x.val
  have eq : freeFactor x.val w.c=AffineB.twelfth x.val := freeFactor_actual _
  have aux := free_upper_entries x.val w.c
  have aux' := free_difference x.val w.c
  dsimp only at aux aux'
  rw [eq] at aux aux'
  obtain ⟨v,l,_⟩ := aux
  obtain ⟨_,k,_,p⟩ := aux'
  obtain ⟨hd,hr⟩ := max_le_iff.mp he.ge
  dsimp only
  simp only [view,k,p,v 3 (by decide),v 5 (by decide),v 6 (by decide),
    l 3 (by decide),l 5 (by decide),l 6 (by decide)]
  rcases lt_or_ge 1 (A.valuation w.x) with hx|hx
  · obtain ⟨a,b⟩ := high_at_pole hc x ht hx hn hd
    refine Or.inr ⟨a,b,?_⟩
    rcases rank_at_pole hc x ht h4 hx hn hd hr with t|⟨s,f,g,_⟩
    · exact Or.inl t
    exact Or.inr ⟨s,f,g⟩
  have hu : 1<A.valuation w.u := by
    by_contra! hu
    obtain ⟨s,t⟩ := low_displacement_integral hc x ht h4
    exact ex (regular_source hc x ht h4 hx hu hc0 s t)
  obtain ⟨_,_,_,a,b,c⟩ := free_top_columns hc x ht hn hd
  have vanish (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :=
    (reads.of_lt (vertical_cut hc x ht h4 hx hu hn hd hr i hi)).2
  exact Or.inl ⟨a.symm.trans (vanish 6 (by decide)),b.symm.trans (vanish 5 (by decide)),
    sub_eq_zero.mp (c.symm.trans (vanish 3 (by decide)))⟩

#print axioms ordinary_chart_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
