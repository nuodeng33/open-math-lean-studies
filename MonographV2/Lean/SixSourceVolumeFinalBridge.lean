import SixSourceGammaDominant
import SixOriginalGoodChoice
open Set MeasureTheory Polynomial MultiplicationBudget
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Connect the already verified probability-region choice theorem to
the exact shifted polynomial source maximum, including the original
Delta and Lambda parameter map. -/
theorem sixOriginalGood_source_choice (x:Fin 31→ℝ) (hx:x∈sixOriginalCube)
    (hg:x∈sixOriginalGood):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    γ≠0 ∧ (sixSourceMax x=|γ|^(2/3:ℝ) ∨
      sixSourceMax x=|sixSourceOmega u c γ|/(19/3) ∨
      sixSourceMax x=Real.sqrt |sixSourceQ u c γ|/57):=by
  dsimp only
  let p:SixFullData:=(sixOriginalReorder x).1
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let Z:=sixRadius (50*|p.1.1|) p.1.2
  let Δ:=actualDelta p.1.1 (p.1.2.1 0) p.2.1
  let Λ:=actualLambda p.1.1 (p.1.2.1 0) p.2.1 p.2.2
  let z:=max (max (Z/(68/5)) (|p.1.1|^(2/3:ℝ)))
    (max (Real.sqrt |Λ/p.1.1|/57) (|Δ/p.1.1|/(19/3)))
  obtain ⟨hp,hchoice⟩:=sixOriginalGood_choice x hx hg
  change p.1.1≠0 at hp
  change z=|p.1.1|^(2/3:ℝ) ∨ z=|Δ/p.1.1|/(19/3) ∨ z=Real.sqrt |Λ/p.1.1|/57 at hchoice
  obtain ⟨hp29,he,_,hp27,hp25,_⟩:=sixOriginalReorder_values x
  have h29:γ=p.1.1:=by
    change sixCenteredInput x 29=(sixOriginalReorder x).1.1.1
    rw [hp29]
    norm_num [sixCenteredInput]
  have h30:u 30=p.1.2.1 0:=by
    change sixCenteredInput x 30=(sixOriginalReorder x).1.1.2.1 0
    rw [he 0]
    norm_num [sixCenteredInput]
  have h27:u 27=p.2.1:=by
    change sixCenteredInput x 27=(sixOriginalReorder x).1.2.1
    rw [hp27]
    norm_num [sixCenteredInput]
  have h25:u 25=p.2.2:=by
    change sixCenteredInput x 25=(sixOriginalReorder x).1.2.2
    rw [hp25]
    norm_num [sixCenteredInput]
  have hγ:γ≠0:=by rw [h29];exact hp
  have hΔ:sixSourceOmega u c γ=Δ/p.1.1:=by
    rw [show c=u 30/16 from rfl,sixSourceDelta_eq u γ hγ,h29,h30,h27]
    rfl
  have hΛ:sixSourceQ u c γ=Λ/p.1.1:=by
    rw [show c=u 30/16 from rfl,sixSourceLambda_eq u γ hγ,h29,h30,h27,h25]
    rfl
  have hz:sixSourceMax x=z:=by
    unfold sixSourceMax
    change max (max (sixRadius (50*|γ|) p.1.2/(68/5)) (|γ|^(2/3:ℝ)))
      (max (Real.sqrt |sixSourceQ u c γ|/57) (|sixSourceOmega u c γ|/(19/3)))=z
    rw [hΔ,hΛ,h29]
  change γ≠0 ∧ (sixSourceMax x=|γ|^(2/3:ℝ) ∨
    sixSourceMax x=|sixSourceOmega u c γ|/(19/3) ∨
    sixSourceMax x=Real.sqrt |sixSourceQ u c γ|/57)
  rw [hz,hΔ,hΛ,h29]
  exact ⟨hp,hchoice⟩

/-- Final published unit-cube volume conclusion from the three actual
source-chart coverage theorems. The three explicit hypotheses are
precisely the still-pending original box obligations, not additional
assumptions on any target. Once the true box consumers are applied,
there is no remaining analytic integration or probability step. -/
theorem sixOriginal_volume_from_regime_circuits
    (hcentral:∀ x:Fin 31→ℝ,sixCenteredInput x 29≠0→
      sixSourceMax x=|sixCenteredInput x 29|^(2/3:ℝ)→
      Computes (inputs ℝ) 6 (centeredPoly 32 x))
    (hcone:∀ x:Fin 31→ℝ,sixCenteredInput x 29≠0→
      sixSourceMax x=|sixSourceOmega (sixCenteredInput x)
        (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/(19/3)→
      Computes (inputs ℝ) 6 (centeredPoly 32 x))
    (houter:∀ x:Fin 31→ℝ,sixCenteredInput x 29≠0→
      sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
        (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57→
      Computes (inputs ℝ) 6 (centeredPoly 32 x)):
    ENNReal.ofReal (99997403/100000000:ℝ)<
      volume (sixOriginalCovered∩sixOriginalCube)/volume sixOriginalCube:=by
  apply sixOriginalCovered_volume_of_chart
  intro x hx
  obtain ⟨hg,hcase⟩:=sixOriginalGood_source_choice x hx.2 hx.1
  have h:Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
    rcases hcase with hc|hc|hc
    · exact hcentral x hg hc
    · exact hcone x hg hc
    · exact houter x hg hc
  exact h

#print axioms sixOriginalGood_source_choice
#print axioms sixOriginal_volume_from_regime_circuits
end
end ChapterSixVolume
