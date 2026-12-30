import KSFullVanishChart

namespace KSEmptyChart
open CategoryTheory KSLocalMove KSVanish
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSSingle (moveRegular)
open KSChannel (input mid output beginAt endAt)
open KSRidge (left right last r)
open KSUniform (labels both)
open KSRegular (simple each)
open scoped KSSite KSProbe
variable (s t : Fin 6) (b : Bool) {p : V}

theorem start (h : planeMap s p ∉ surface s) :
    contracts p (simple KSRidge.R) beginAt r := by
  have t' : both p=∅ := Set.not_nonempty_iff_eq_empty.mp ((KSUniform.joint p s).not.mpr h)
  obtain ⟨a⟩ := KSOffKoszul.pair (ρ:=id) (p:=p) contDiff_id t'
  exact contracts.retract KSDeflate.origin (KSConeRows.summed a)

theorem finish (h : planeMap s p ∉ surface t) :
    contracts p (each Γ KSBlock.stage) endAt (last s t) := by
  rw [←KSProjection.move s t] at h
  have t' := Set.not_nonempty_iff_eq_empty.mp ((KSUniform.joint _ t).not.mpr h)
  obtain ⟨a⟩ := KSOffKoszul.pair (p:=p) (moveRegular s t) t'
  exact contracts.retract (KSDeflate.endPoint s t) (KSConeRows.product a)

variable (M : Type) [AddCommGroup M] [Module ℂ M]

theorem west (h : ¬KSReframe.simple s b (planeMap s p)) :
    contracts p (simple (KSRidge.B M)) (input M) (left M b) := by
  have t' := Set.not_nonempty_iff_eq_empty.mp ((KSUniform.onto p b s).not.mpr h)
  obtain ⟨a⟩ := KSOffKoszul.first (M:=M) (ρ:=id) (p:=p) contDiff_id b t'
  exact contracts.retract (KSDeflate.upper b M) (KSConeRows.summed a)

theorem east (h : ¬KSReframe.simple t b (planeMap s p)) :
    contracts p (each Period (KSBlock.singleBar M)) (output M) (right s t M b) := by
  rw [←KSProjection.move s t] at h
  have t' := Set.not_nonempty_iff_eq_empty.mp ((KSUniform.onto _ b t).not.mpr h)
  obtain ⟨a⟩ := KSOffKoszul.first (M:=M) (p:=p) (moveRegular s t) b t'
  exact contracts.retract (KSDeflate.lower s t b M) (KSConeRows.product a)

end
end KSEmptyChart