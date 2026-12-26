import SixSourceOuterChoice
import SixCone00Chart
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual original Omega cone source -> six-gate circuit, with only
the original cone residual-row numerical certificate as remaining
hypothesis. Neither original high coefficient is replaced. -/
theorem sixSource_omega_cone_computes (x:Fin 31→ℝ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=|sixSourceOmega (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/(19/3))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixCone00RowTerm (evalGraphReal sixTauOps
        (sixCone00InputReal v)) i.val)).sum-sixCone00RadReal i*v (Fin.natAdd 26 i)|<sixCone00RadReal i):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨ha32,ha31,ha30,ha29,_,_⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hg
  obtain ⟨hΩ,hs,hτ,hκ⟩:=sixSource_omega_dominant x hg hdom
  have hTarget:∀ j:Fin 26,|sixConeEll a c γ j|≤(9*|a 27|)^(sixConeWeights.getD j.val 0):=by
    intro j
    by_cases hj:j.val<24
    · let i:Fin 24:=⟨j.val,hj⟩
      have he:j=Fin.castLE (by decide:24≤26) i:=Fin.ext rfl
      rw [he,sixConeEll_slot]
      change |a (sixConeSlot i)| ≤ (9*|a 27|)^(sixConeWeights.getD i.val 0)
      rw [←sixConeSlot_weight i]
      exact hs i
    · have he:j=24∨j=25:=by
        by_cases h:j.val=24
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by omega))
      rcases he with rfl|rfl
      · rw [sixConeEll_tau]
        exact hτ
      · rw [sixConeEll_kap]
        exact hκ
  have h:=sixCone00_chart_computes a c γ ha32 ha31 ha30 ha29 hΩ hTarget hrows
  rw [six_source_shift_reconstruct u c γ hg,sixCenteredInput_polynomial x] at h
  exact h


#print axioms sixSource_omega_cone_computes
end
end ChapterSixVolume
