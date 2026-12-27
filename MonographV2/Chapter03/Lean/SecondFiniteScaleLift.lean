import SecondFiniteScaleJetSound
import SecondFiniteValuationGrade

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial
noncomputable section
set_option maxHeartbeats 900000

/-- The literal homogeneous lift of a normalized direction scalar. X is
only the formal small second-direction scale; the first-direction odd
part is represented by the original outer square-zero coordinate. -/
def finiteScaleMonomial {D:Type} [CommRing D] (j:ℕ) (y:D):DualNumber D[X]:=
  match j%4 with
  | 0=>⟨C y,0⟩
  | 1=>⟨0,C y⟩
  | 2=>⟨C y*X,0⟩
  | _=>⟨0,C y*X⟩

theorem finiteScaleMonomial_good {D:Type} [CommRing D] (j:ℕ) (y:D):
    finiteScaleColor j (finiteScaleMonomial j y):=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h
  · rw [finiteScaleColor,finiteScaleMonomial,h]
    exact ⟨rfl,trivial⟩
  · rw [finiteScaleColor,finiteScaleMonomial,h]
    exact ⟨rfl,trivial⟩
  · rw [finiteScaleColor,finiteScaleMonomial,h]
    change (0:D[X])=0 ∧ X∣C y*X
    exact ⟨rfl,⟨C y,mul_comm _ _⟩⟩
  · rw [finiteScaleColor,finiteScaleMonomial,h]
    change (0:D[X])=0 ∧ X∣C y*X
    exact ⟨rfl,⟨C y,mul_comm _ _⟩⟩

/-- The selected residue of a homogeneous literal lift is the actual
normalized scalar, not an unrelated chart coordinate. -/
theorem finiteScaleMonomial_pick {D E:Type} [CommRing D] [CommRing E]
    (ρ:D→+*E) (j:ℕ) (y:D):
    finiteScalePick j (finiteDualScaleMap (finiteScaleJet ρ) 1 (finiteScaleMonomial j y))=ρ y:=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h
  · rw [finiteScalePick,finiteScaleMonomial,h]
    change ρ ((C y).coeff 0)=ρ y
    rw [coeff_C_zero]
  · rw [finiteScalePick,finiteScaleMonomial,h]
    change (1*finiteScaleJet ρ (C y)).fst=ρ y
    rw [one_mul]
    change ρ ((C y).coeff 0)=ρ y
    rw [coeff_C_zero]
  · rw [finiteScalePick,finiteScaleMonomial,h]
    change ρ ((C y*X).coeff 1)=ρ y
    rw [show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_C_zero]
  · rw [finiteScalePick,finiteScaleMonomial,h]
    change (1*finiteScaleJet ρ (C y*X)).snd=ρ y
    rw [one_mul]
    change ρ ((C y*X).coeff 1)=ρ y
    rw [show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_C_zero]

/-- Entire homogeneous nested dual residue of the literal scale lift.
This identifies the evaluated original program with a program over actual
residue scalars, not just separate selected coefficient equations. -/
def finiteJetMonomial {E:Type} [CommRing E] (j:ℕ) (y:E):DualNumber (DualNumber E):=
  match j%4 with
  | 0=>⟨⟨y,0⟩,0⟩
  | 1=>⟨0,⟨y,0⟩⟩
  | 2=>⟨⟨0,y⟩,0⟩
  | _=>⟨0,⟨0,y⟩⟩

theorem finiteScaleJet_C {D E:Type} [CommRing D] [CommRing E] (ρ:D→+*E) (y:D):
    finiteScaleJet ρ (C y)= (⟨ρ y,0⟩:DualNumber E):=by
  ext
  · change ρ ((C y).coeff 0)=ρ y
    rw [coeff_C_zero]
  · change ρ ((C y).coeff 1)=0
    rw [coeff_C,ite_eq_right (by decide),map_zero]

theorem finiteScaleJet_CX {D E:Type} [CommRing D] [CommRing E] (ρ:D→+*E) (y:D):
    finiteScaleJet ρ (C y*X)= (⟨0,ρ y⟩:DualNumber E):=by
  ext
  · change ρ ((C y*X).coeff 0)=0
    rw [coeff_mul_X_zero,map_zero]
  · change ρ ((C y*X).coeff 1)=ρ y
    simpa only [Nat.zero_add,coeff_C_zero] using congrArg ρ (coeff_mul_X (C y) 0)

theorem finiteScaleMonomial_jet {D E:Type} [CommRing D] [CommRing E]
    (ρ:D→+*E) (j:ℕ) (y:D):
    finiteDualScaleMap (finiteScaleJet ρ) 1 (finiteScaleMonomial j y)=finiteJetMonomial j (ρ y):=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h
  · rw [finiteScaleMonomial,finiteJetMonomial,h]
    change (⟨finiteScaleJet ρ (C y),1*finiteScaleJet ρ 0⟩:DualNumber (DualNumber E))=_
    rw [one_mul,map_zero,finiteScaleJet_C]
    rfl
  · rw [finiteScaleMonomial,finiteJetMonomial,h]
    change (⟨finiteScaleJet ρ 0,1*finiteScaleJet ρ (C y)⟩:DualNumber (DualNumber E))=_
    rw [one_mul,map_zero,finiteScaleJet_C]
    rfl
  · rw [finiteScaleMonomial,finiteJetMonomial,h]
    change (⟨finiteScaleJet ρ (C y*X),1*finiteScaleJet ρ 0⟩:DualNumber (DualNumber E))=_
    rw [one_mul,map_zero,finiteScaleJet_CX]
    rfl
  · rw [finiteScaleMonomial,finiteJetMonomial,h]
    change (⟨finiteScaleJet ρ 0,1*finiteScaleJet ρ (C y*X)⟩:DualNumber (DualNumber E))=_
    rw [one_mul,map_zero,finiteScaleJet_CX]
    rfl

/-- Every genuine valuation-graded coefficient admits the literal integral
scale lift inside its own valuation subring. The same nonzero A and B are
used for every source and target slot. -/
theorem finiteScaleMonomial_lift {K Γ:Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V:Valuation K Γ) (A B:K) (hA:A≠0) (hB:B≠0) (j:ℕ) (z:DualNumber K)
    (hz:finiteValColor V (V A) (V B) j z):
    let I:=V.valuationSubring.toSubring
    ∃ y:I, finiteDualScaleMap (eval₂RingHom I.subtype A) B (finiteScaleMonomial j y)=z:=by
  dsimp only
  let I:=V.valuationSubring.toSubring
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h
  · simp only [finiteValColor,h] at hz
    let y:I:=⟨z.fst,hz.2⟩
    refine ⟨y,?_⟩
    rw [finiteScaleMonomial,h]
    ext
    · change (C y).eval₂ I.subtype A=z.fst
      rw [eval₂_C]
      rfl
    · change B*(0:I[X]).eval₂ I.subtype A=z.snd
      rw [eval₂_zero,mul_zero,hz.1]
  · simp only [finiteValColor,h] at hz
    have hy:V (z.snd/B)≤1:=by rw [map_div₀];exact div_le_one_of_le₀ hz.2 zero_le
    let y:I:=⟨z.snd/B,hy⟩
    refine ⟨y,?_⟩
    rw [finiteScaleMonomial,h]
    ext
    · change (0:I[X]).eval₂ I.subtype A=z.fst
      rw [eval₂_zero,hz.1]
    · change B*(C y).eval₂ I.subtype A=z.snd
      rw [eval₂_C]
      change B*(z.snd/B)=z.snd
      field_simp
  · simp only [finiteValColor,h] at hz
    have hy:V (z.fst/A)≤1:=by rw [map_div₀];exact div_le_one_of_le₀ hz.2 zero_le
    let y:I:=⟨z.fst/A,hy⟩
    refine ⟨y,?_⟩
    rw [finiteScaleMonomial,h]
    ext
    · change (C y*X).eval₂ I.subtype A=z.fst
      rw [eval₂_mul,eval₂_C,eval₂_X]
      change z.fst/A*A=z.fst
      field_simp
    · change B*(0:I[X]).eval₂ I.subtype A=z.snd
      rw [eval₂_zero,mul_zero,hz.1]
  · simp only [finiteValColor,h] at hz
    have hy:V (z.snd/(A*B))≤1:=by rw [map_div₀,map_mul];exact div_le_one_of_le₀ hz.2 zero_le
    let y:I:=⟨z.snd/(A*B),hy⟩
    refine ⟨y,?_⟩
    rw [finiteScaleMonomial,h]
    ext
    · change (0:I[X]).eval₂ I.subtype A=z.fst
      rw [eval₂_zero,hz.1]
    · change B*(C y*X).eval₂ I.subtype A=z.snd
      rw [eval₂_mul,eval₂_C,eval₂_X]
      change B*(z.snd/(A*B)*A)=z.snd
      field_simp

#print axioms finiteScaleMonomial_good
#print axioms finiteScaleMonomial_pick
#print axioms finiteScaleMonomial_jet
#print axioms finiteScaleMonomial_lift
end
end MultiplicationBudget.BReflection.Semilinear
