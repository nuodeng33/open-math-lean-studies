import FirstPoleTraceSlices
import FirstPoleTraceCut
import FirstPoleMidDegree

/-! The two alternatives for the top odd slot use the same number
of generators. If that slot vanishes we retain the second entry of
the octic, and if it is nonzero we recover this entry by division. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem read_middle_pair (hn : τ≠0) (hs : A.valuation τ<1)
    {x a b : K} (hx : known A τ D 0 x) (hb : known A τ D 0 b)
    (ha : A.valuation a<1)
    {T V W L R B : K[X]} (hv : Centered V 8) (ho : Centered B 8)
    (hl : L.natDegree≤6) (hr : R.natDegree≤11)
    (e : T=L+V*W) (hz : T.coeff 0=0)
    (v : (parityGrade A.valuation (A.valuation τ)).Good V)
    (w : tracked A τ D W)
    (o : (parityGrade A.valuation (A.valuation τ)).Good B)
    (r : (parityGrade A.valuation (A.valuation τ)).Good R)
    (l : (parityGrade A.valuation (A.valuation τ)).Good L)
    (v0 : view A τ V 0∈D) (v1 : view A τ V 1∈D)
    (v4 : view A τ V 4∈D) (v5 : view A τ V 5∈D) (v6 : view A τ V 6∈D)
    (third : view A τ V 3 = view A τ V 6*view A τ W 1+view A τ V 5*view A τ W 2-
      2*view A τ W 2*view A τ W 1) :
    let G := shiftPair V W b
    let Q := adjustL W L B G x
    V-B=C x*G → Q.natDegree≤6 → lowSpace ((C a*R+Q*G)%ₘB) →
    view A τ Q 6∈D → view A τ Q 4∈D → view A τ Q 5∈D →
    (view A τ Q 5=0 → view A τ V 2∈D) →
    tracked A τ D V ∧ tracked A τ D L := by
  intro G Q hG hQ low q6 q4 q5 h2
  let p := parityGrade A.valuation (A.valuation τ)
  have v3 : view A τ V 3∈D := by
    have two : (2 : ResidueField A)∈D := by
      rw [←one_add_one_eq_two]
      exact D.add_mem D.one_mem D.one_mem
    rw [third]
    exact D.sub_mem (D.add_mem (D.mul_mem v6 (w.2 1)) (D.mul_mem v5 (w.2 2)))
      (D.mul_mem (D.mul_mem two (w.2 2)) (w.2 1))
  have g : tracked A τ D G :=
    (tracked_wbar_slots hn hs (V:=V) ⟨v 6,v6⟩ ⟨v 5,v5⟩ w).add hn hb.C
  have oeq := translated_slot hn v o hG (hx.C.mul hn hs g)
  have bo := odd_octic_slots ho ((oeq 1).mp v1) ((oeq 3).mp v3) ((oeq 5).mp v5)
  have q : p.Good Q :=
    p.good_sub l (p.good_mul hx.C.1 (p.good_sub o (p.good_mul w.1 g.1)))
  obtain ⟨q3,q2,q1,piv⟩ := shadow_slots hn hs ha ho (shiftPair_top V W b)
    hQ hr low o g.1 r q q4 q6 q5 (g.shadows 0) (g.shadows 1) ((oeq 4).mp v4)
      ((oeq 6).mp v6) bo
  have v2 : view A τ V 2∈D := by
    by_cases z : view A τ Q 5=0
    · exact h2 z
    exact (oeq 2).mpr (piv z)
  have tv : tracked A τ D V := by
    refine tracked_centered (n:=6) hv (by decide) v ?_
    intro i hi
    interval_cases i
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5
    · exact v6
  have toct : tracked A τ D B := ⟨o,fun i => (oeq i).mp (tv.2 i)⟩
  have tl := hx.C.mul hn hs (toct.sub hn (w.mul hn hs g))
  have tlq : L-Q=C x*(B-W*G) := by unfold Q adjustL;rw [sub_sub_cancel]
  refine ⟨tv,tracked_zero_lower hn hs e hz hl tv w l ?_⟩
  intro i hlo hhi
  apply (translated_slot hn l q tlq tl i).mpr
  interval_cases i
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6

#print axioms read_middle_pair
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
