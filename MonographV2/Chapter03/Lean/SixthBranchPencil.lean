import SixthBranchLabels
import SixthBranchInitial

/-! The target and denominator used in the original first pencil. The
last comparison needed by this file consists of two finite jets. -/
namespace MF25.ReflectionSixthPacket.Labels
open MultiplicationBudget Chart PowerSeries Lift.Poly.Weighted
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
variable {K E : Type} [Field K] [Field E]
    (ι : K⟦X⟧ →+* E) (v : NormalB.Labels K)

def pencil : NormalB.Labels E :=
  fun j => ι (C (v j)*(X^15)^(j.val%2))

theorem direction : pencil ι v 29=ι (X^15)*ι (C (v 29)) := by
  change ι (C (v 29)*(X^15)^1)=_
  rw [pow_one,map_mul,mul_comm]

theorem units (hi : Function.Injective ι) :
    (ι.comp C) ∘ ratios v=Source.ratios (pencil ι v) (pencil ι v 29) := by
  let g := ι.comp C
  have t : ι (X^15)≠0 := Branches.mapped_ne ι hi (pow_ne_zero _ X_ne_zero)
  funext j
  rw [Function.comp_apply,ratios,Source.ratios]
  by_cases e : j.val%2=0
  · rw [ite_eq_left e,ite_eq_left e,pencil,e,pow_zero,mul_one]
    rfl
  · have a : j.val%2=1 := by omega
    rw [ite_eq_right e,ite_eq_right e,direction,pencil,a,pow_one,map_mul]
    change g (v j/v 29)=(g (v j)*ι (X^15))/(ι (X^15)*g (v 29))
    rw [map_div₀,mul_comm (ι (X^15)),mul_div_mul_right _ _ t]

variable [CharZero K] [CharZero E] [IsAlgClosed K] [IsAlgClosed E]

theorem degree (hi : Function.Injective ι) (hv : AlgebraicIndependent ℚ v)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z)≤1)
    (tiny : V.valuation (ι X)<1) (y : NormalB.Labels E)
    (target : y=pencil ι v) (hy : AlgebraicIndependent ℚ y)
    (F : Polynomial E) (hf : F.coeff 32≠0) (he : NormalB.normalized F=NormalB.target y)
    (jets : InitialJets (ratios v) (six (ratios v))) :
    Nat.card (OrderedCenter V.valuation (y 29) F hf y hy he)=12 := by
  subst y
  exact jets.degree (independent hv) (hv.ne_zero 29) hi V integral tiny _ rfl
    (units ι v hi) F hf hy he (direction ι v)

theorem normalized (hi : Function.Injective ι) (hv : AlgebraicIndependent ℚ v)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z)≤1)
    (tiny : V.valuation (ι X)<1) (y : NormalB.Labels E)
    (target : y=pencil ι v) (jets : InitialJets (ratios v) (six (ratios v))) :
    Nat.card (ChartPoints (Chart.physical (NormalB.target y) (center V.valuation)
      (y 29)) (y 29))=36 := by
  let d := (jets.checks.pair (independent hv) (hv.ne_zero 29)).packet
  have h29 : y 29=d.direction ι := by
    rw [target]
    exact direction ι v
  have images : (ι.comp C) ∘ ratios v=Source.ratios y (d.direction ι) := by
    rw [←h29,target]
    exact units ι v hi
  obtain ⟨e⟩ := jets.checks.physical (independent hv) (hv.ne_zero 29)
    hi V integral tiny y rfl images
  obtain ⟨a⟩ := series_solutions d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation
  rw [h29]
  change Nat.card (d.Points ι V.valuation y)=36
  rw [Nat.card_congr e]
  change Nat.card (SeriesSolutions d.T)=36
  rw [Nat.card_congr a,Nat.card_eq_fintype_card]
  exact normalized_count _ one_ne_zero

#print axioms normalized
#print axioms direction
#print axioms units
#print axioms degree
end
end MF25.ReflectionSixthPacket.Labels
