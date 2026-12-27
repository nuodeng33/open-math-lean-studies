import FirstPeakPhase
import FirstPeakReduction

/-! The actual eleven rows specialize at the original odd residue field
if the scaled source is bounded and either high pivot has been fixed.
The labels of this residue field need no new independence assumption. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare IsLocalRing Tail
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

theorem Model.monomial [CharZero (ResidueField A)] (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (hw : Compact A.valuation w) :
    rows (X^32) (reduced A w)=0 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let φ := rat A.subtype
  let ψ := rat (residue A)
  let a := fun j => liftTo A (FreeRows.vec w j) (hw j)
  let b := FreeRows.input a
  have up : mapInput φ b=w := by
    apply vec_inj
    rw [natural_vec]
    funext j
    rw [Function.comp_apply,show FreeRows.vec b j=a j from vec_input _ _]
    rfl
  have down : mapInput ψ b=reduced A w := by
    apply vec_inj
    rw [natural_vec]
    funext j
    rw [Function.comp_apply,show FreeRows.vec b j=a j from vec_input _ _,reduced,vec_input]
    exact (red_of (a j)).symm
  have e := rows_map φ h.overY_top b
  rw [up,show h.overY.map φ.toRingHom=Y from h.overY_up,h.solve] at e
  have k : rows h.overY b=0 := by
    funext j
    apply Subtype.ext
    change φ (rows h.overY b j)=φ 0
    rw [map_zero]
    exact congrFun e j
  have t := rows_map ψ h.overY_top b
  rw [down,show h.overY.map ψ.toRingHom=X^32 from h.overY_down,k] at t
  rw [←t]
  funext j
  exact map_zero ψ

variable {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem Passage.descend (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (h : Passage A.valuation (original K σ) ρ)
    (hw : Compact A.valuation (inputAt (original K σ) ρ))
    (pivot : ((highCoeffs (original K σ).val).atScale ρ).a=1 ∨
      ((highCoeffs (original K σ).val).atScale ρ).b=1) :
    ∃ u : RowInput (peakK q), rows (X^32) u=0 ∧
      ∀ i, FreeRows.vec u i=0 ↔
        A.valuation (FreeRows.vec (inputAt (original K σ) ρ) i)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have choice : ∃ δ, Descends A.valuation (firstMap σ) ρ δ := by
    rcases pivot with a|b
    · apply choose_phase A.valuation (firstMap σ) (u:=coordinate 0) h.nz (Or.inl rfl : 2=2 ∨ 2=3)
      exact (source_grade σ ρ 0).symm.trans a
    · apply choose_phase A.valuation (firstMap σ) (u:=coordinate 1) h.nz (Or.inr rfl : 3=2 ∨ 3=3)
      exact (source_grade σ ρ 1).symm.trans b
  obtain ⟨_,he⟩ := choice
  exact capture_chart hs he _ hw (source_grade σ ρ) ((h.model hc).monomial hc hw)

#print axioms Model.monomial
#print axioms Passage.descend
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
