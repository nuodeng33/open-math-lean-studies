import FirstPeakPlace
import FirstRowSpecialize
import BReflection.Mod31CoeffReduction

/-! Passing the balanced equations to an actual odd number field and an auxiliary place over 31. The auxiliary residue field is only used for the obstruction test. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare IsLocalRing
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 40000

inductive At31 (P : ∀ (E : Type) [Field E] [CharZero E], Prop) : Prop where
  | intro (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L]
      (degree : Odd (Module.finrank ℚ L))
      [IsDedekindDomain (integralClosure ℤ L)] [IsFractionRing (integralClosure ℤ L) L]
      (w : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ L))
      (base : w.asIdeal.LiesOver prime31Ideal)
      (e : Odd (w.asIdeal.ramificationIdx ℤ)) (f : Odd (w.asIdeal.inertiaDeg ℤ))
      (size : w.valuation L ((31:L)⁻¹)=WithZero.exp (w.asIdeal.ramificationIdx ℤ : ℤ))
      (modulus : CharP (ResidueField (w.valuation L).valuationSubring) 31)
      (three : ¬IsSquare (3 : ResidueField (w.valuation L).valuationSubring))
      (six : ¬IsSquare (6 : ResidueField (w.valuation L).valuationSubring))
      (discriminant : ¬IsSquare (-231 : ResidueField (w.valuation L).valuationSubring))
      (point : P L) : At31 P

theorem locate31 {P : ∀ (E : Type) [Field E] [CharZero E], Prop}
    (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hd : Odd (Module.finrank ℚ L)) (z : P L) : At31 P := by
  let _ : IsDedekindDomain (integralClosure ℤ L) := integralClosure.isDedekindDomain ℤ ℚ L
  let _ : IsFractionRing (integralClosure ℤ L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L _
  obtain ⟨w,b,e,f,s,h3,h6,h231⟩ := odd_numberfield_valuation31 L hd
  let _ : w.asIdeal.LiesOver prime31Ideal := b
  have p : CharP (ResidueField (w.valuation L).valuationSubring) 31 :=
    charP_of_injective_ringHom (mod31ToAdicResidue (L:=L) w).injective 31
  exact .intro L hd w b e f s p h3 h6 h231 z

def tiedPoint (E : Type) [Field E] [CharZero E] :=
  ∃ w : RowInput E, rows (X^32) w=0 ∧ w.a≠0 ∧ w.b≠0

theorem tied31 (q : FirstPlaces) (hf : Odd (firstInertia q)) (h : tiedPoint (peakK q)) :
    At31 tiedPoint := by
  obtain ⟨w,sol,a,b⟩ := h
  obtain ⟨hy,ho⟩ := odd_labels q hf
  let flag : Bool → Fin 11 := fun i => if i then 1 else 0
  have guard (i : Bool) : FreeRows.vec w (flag i)≠0 := by
    cases i
    · exact a
    exact b
  obtain ⟨p,hp,hd,x,hx,_,hg⟩ := FreeRows.specialize (peakY q) hy ho
    (fun _ : Empty => 0) flag w (fun i => congrFun sol i) (fun i => i.elim) guard
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  apply locate31 (AdjoinRoot p) hd
  exact ⟨FreeRows.input x,funext hx,hg false,hg true⟩

#print axioms locate31
#print axioms tied31
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
