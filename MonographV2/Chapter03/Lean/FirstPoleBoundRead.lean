import FirstPoleCaps
import FirstPoleUnits

/-! A low remainder and the top slot determine all but seven of the
coefficients used to reconstruct R. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2010000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem tracked_upper_shift (hn : τ≠0) (hs : A.valuation τ<1)
    {V W : K[X]} (v : tracked A τ D V) (w : tracked A τ D W) :
    tracked A τ D (wbar V W) := by
  let g := traceGrade A hn hs D
  have a := (trace_iff hn hs _).mpr v
  have b := (trace_iff hn hs _).mpr w
  have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
    rw [sub_eq_add_neg]
    exact g.add (g.period (by decide) (a 6)) (g.neg (b 2))
  have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
    rw [sub_eq_add_neg]
    exact g.add (g.period (by decide) (a 5)) (g.neg (b 1))
  apply (trace_iff hn hs _).mp
  exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
    (by simpa only [pow_one] using g.mono h1)

theorem tracked_lowspace {Q : K[X]} (hq : lowSpace Q)
    (q : (parityGrade A.valuation (A.valuation τ)).Good Q)
    (h : ∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 → view A τ Q j∈D) :
    tracked A τ D Q := by
  apply tracked_degree hq.1 q
  intro i hi
  by_cases hz : i=3
  · subst i
    rw [view,hq.2,layer_zero]
    exact D.zero_mem
  exact h i (by omega)

theorem tracked_last_seven (hn : τ≠0) (hs : A.valuation τ<1)
    {R B H : K[X]} (hb : Centered B 8) (hr : R.natDegree≤11)
    (b : tracked A τ D B) (q : tracked A τ D H)
    (r : (parityGrade A.valuation (A.valuation τ)).Good R)
    (top : known A τ D 11 (R.coeff 11))
    (low : lowSpace ((R+H)%ₘB))
    (slots : ∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 → view A τ ((R+H)%ₘB) j∈D)
    (high : ∀ j, j≤2 → view A τ (R/ₘB) j∈D) :
    tracked A τ D R := by
  let g := parityGrade A.valuation (A.valuation τ)
  have he : B.natDegree%4=0 := by rw [hb.degree]
  have rem : (R%ₘB).natDegree<8 := rem_bound hb.monic hb.degree (by decide)
  have deg : (R/ₘB).natDegree≤3 := by
    rw [natDegree_divByMonic _ hb.monic,hb.degree]
    omega
  have eq := modByMonic_add_div R B
  have up : (R/ₘB).coeff 3=R.coeff 11 := by
    have t := congrArg (fun P : K[X] => P.coeff (8+3)) eq
    change (R%ₘB+B*(R/ₘB)).coeff (8+3)=R.coeff 11 at t
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (R%ₘB).natDegree < 8+3),
      zero_add,high_coeff_mul hb.degree.le deg,hb.top,one_mul] at t
    exact t
  obtain ⟨z,_⟩ := g.good_div_mod R B r b.1 hb.monic he
  have tq : tracked A τ D (R/ₘB) := by
    refine tracked_degree deg z ?_
    intro i hi
    rcases (show i≤2 ∨ i=3 by omega) with e|rfl
    · exact high i e
    rw [view,up]
    exact (top.cast (j:=3) (by decide)).2
  have s := tracked_lowspace low
    (g.good_div_mod _ _ (g.good_add r q.1) b.1 hb.monic he).2 slots
  have p := s.sub hn (q.division hn hs b hb.monic he).2
  rw [add_modByMonic,add_sub_cancel_right] at p
  exact eq ▸ p.add hn (b.mul hn hs tq)

#print axioms tracked_upper_shift
#print axioms tracked_last_seven
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
