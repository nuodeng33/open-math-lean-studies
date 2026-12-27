import FirstPoleQRead
import FirstPoleReadout

/-! Exact subfield test for the first coefficient of the reciprocal cubic.
The other terms are known from V and the two upper coefficients of P. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 18000

variable {K : Type} [Field K] {A : ValuationSubring K}
    [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem const_read (hn : τ≠0) (hs : A.valuation τ<1) {Y T : K[X]}
    (hy : Centered Y 32) (ht : Centered T 12)
    (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (v : tracked A τ D (vOf Y T))
    (p : (parityGrade A.valuation (A.valuation τ)).Good (pOf Y T))
    (p8 : view A τ (pOf Y T) 8 ∈ D) (e : view A τ (pOf Y T) 11 ∈ D)
    (i : ℕ) (hi : 3 ≤ i) :
    view A τ (shiftR0 (Y/ₘT) (vOf Y T)) i ∈ D ↔ view A τ (pOf Y T) i ∈ D := by
  let V := vOf Y T
  let P := pOf Y T
  have top : known A τ D 11 (P.coeff 11) := ⟨p 11,e⟩
  have top8 : known A τ D 8 (P.coeff 8) := ⟨p 8,p8⟩
  have k : known A τ D 0 (P.coeff 8-P.coeff 11*V.coeff 5) :=
    known.sub hn (top8.cast (by decide)) ((top.mul hn hs (v.known_at 5)).cast (by decide))
  have a : known A τ D i (P.coeff 11*V.coeff (i-3)) :=
    (top.mul hn hs (v.known_at (i-3))).cast (by omega)
  have b : known A τ D i ((P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff i) :=
    (k.mul hn hs (v.known_at i)).cast (by omega)
  have h := a.add hn b
  rw [view,slot_R0 hy ht h10 h9 i hi,layer_sub hn (p i) h.1]
  constructor
  · intro m
    have f := D.add_mem m h.2
    rw [sub_add_cancel] at f
    exact f
  intro m
  exact D.sub_mem m h.2

#print axioms const_read
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
