import SixSourceTopElimination
import SixTau00Chart
import WeightedDilation
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

/-- The six actual top shifted slots used by Chart, including simultaneous
Omega and q. All coefficients are those of the original source polynomial. -/
theorem six_source_top_slots (u:ℕ→ℝ) (c γ:ℝ)
    (h32:u 32=1) (h31:u 31=0) (h30:u 30=16*c) (h29:u 29=γ) (hg:γ≠0):
    let a:=sixSourceShiftSlots u c γ
    a 32=1 ∧ a 31=0 ∧ a 30=0 ∧ a 29=1 ∧
      a 27=sixSourceOmega u c γ ∧ a 25=sixSourceQ u c γ:=by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (sixSourceShiftEven u c).coeff 16=1
    rw [six_source_even_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose,h32]
  · change (sixSourceShiftOdd u c γ).coeff 15=0
    rw [six_source_odd_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose,h31]
  · change (sixSourceShiftEven u c).coeff 15=0
    rw [six_source_even_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose,h32,h30]
  · change (sixSourceShiftOdd u c γ).coeff 14=1
    rw [six_source_odd_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose,h31,h29,hg]
  · change (sixSourceShiftOdd u c γ).coeff 13=sixSourceOmega u c γ
    rw [six_source_odd_coeff]
    (norm_num [Finset.sum_range_succ,Nat.choose,h31,h29,hg,sixSourceOmega]; ring)
  · change (sixSourceShiftOdd u c γ).coeff 12=sixSourceQ u c γ
    rw [six_source_odd_coeff]
    (norm_num [Finset.sum_range_succ,Nat.choose,h31,h29,hg,sixSourceQ,sixSourceOmega]; ring)

/-- Actual centered monic 32nd-degree polynomial source coefficients:
31 unrestricted lower rows; row31=0, row32=1. -/
def sixCenteredInput (x:Fin 31→ℝ) (i:ℕ):ℝ:=
  if h:i<31 then x ⟨i,h⟩ else if i=32 then 1 else 0

theorem sixCenteredInput_polynomial (x:Fin 31→ℝ):
    (∑ i∈Finset.range 33,C (sixCenteredInput x i)*X^i)=centeredPoly 32 x:=by
  have hs:(∑ i∈Finset.range 31,C (sixCenteredInput x i)*X^i)=
      ∑ i:Fin 31,C (x i)*X^i.val:=by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [sixCenteredInput,i.isLt]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hs]
  simp [sixCenteredInput,centeredPoly,add_comm]

/-- The first original central chart actually computes the source
polynomial, not merely the 33 normalized formal slots. The exact original
gamma²=1, exterior q guard and row-certificate premises are unchanged. -/
theorem sixTau00_source_computes (u:ℕ→ℝ) (c γ:ℝ)
    (hgamma:γ^2=1) (h32:u 32=1) (h31:u 31=0) (h30:u 30=16*c) (h29:u 29=γ)
    (hTarget:sixTau00TargetAllowed
      (sixTau00TargetExterior (sixSourceShiftSlots u c γ) c))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    Computes (inputs ℝ) 6 (∑ i∈Finset.range 33,C (u i)*X^i):=by
  have hg:γ≠0:=by intro h;rw [h] at hgamma;norm_num at hgamma
  obtain ⟨ha32,ha31,ha30,ha29,_,_⟩:=six_source_top_slots u c γ h32 h31 h30 h29 hg
  rw [←six_source_shift_reconstruct u c γ hg]
  exact sixTau00_chart_computes (sixSourceShiftSlots u c γ) c γ hgamma
    ha32 ha31 ha30 ha29 hTarget hrows

theorem sixTau00_centered_computes (x:Fin 31→ℝ)
    (hgamma:(sixCenteredInput x 29)^2=1)
    (hTarget:sixTau00TargetAllowed (sixTau00TargetExterior
      (sixSourceShiftSlots (sixCenteredInput x) (sixCenteredInput x 30/16)
        (sixCenteredInput x 29)) (sixCenteredInput x 30/16)))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  rw [←sixCenteredInput_polynomial x]
  refine sixTau00_source_computes (sixCenteredInput x) (sixCenteredInput x 30/16)
    (sixCenteredInput x 29) hgamma ?_ ?_ ?_ rfl hTarget hrows
  · norm_num [sixCenteredInput]
  · norm_num [sixCenteredInput]
  · ring

#print axioms six_source_top_slots
#print axioms sixCenteredInput_polynomial
#print axioms sixTau00_centered_computes
end
end ChapterSixVolume
