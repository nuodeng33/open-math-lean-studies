import SecondPoleLinkPeakPolarDecode

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakPhysical (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]

structure Physical (A : ValuationSubring K) (y : Fin 31→K) (ρ B : K)
    (w : RowInput (DualNumber K)) : Prop where
  data : PeakData A.valuation (peakHalfLabels (ρ^2) B (secondDualTargetLabels y)) w
  scale : ρ≠0
  small : A.valuation ρ<1
  label : ∀ i, A.valuation (y i)≤1
  top : A.valuation (y 29)=1
  odd : A.valuation (direction y ρ B)=1
  unit : w.f.fst=1
  pole : 1<A.valuation w.c.fst
  low : ∀ j, A.valuation (entries (peakRegularRow w) (direction y ρ B) j)<1

def position (ρ B : K) (y : Fin 31→K) (w : RowInput (DualNumber K)) :=
  relocate ρ (Labels.ratios y) (direction y ρ B) (peakRegularRow w)

def Spans (ρ B : K) (y : Fin 31→K) (w : RowInput (DualNumber K))
    (z d b : K) (x : Fin 9→K) : Prop :=
  ∀ i, position ρ B y w i=rates z d b i*x i

#print axioms Physical
#print axioms position
#print axioms Spans

namespace Physical
variable {A : ValuationSubring K} {ρ B : K} {y : Fin 31→K} {w : RowInput (DualNumber K)}
variable (h : Physical A y ρ B w)
include h

theorem ratio_bound (i : Fin 31) : A.valuation (Labels.ratios y i)≤1 := by
  unfold Labels.ratios
  split
  · exact h.label i
  rw [map_div₀,h.top,div_one]
  exact h.label i


theorem angular (s t : Side) (u v : K) (nz : u*v≠0) (x : Fin 9→K)
    (e : Spans ρ B y w (u*v) (depth s t u v) (slope s t u v) x) :
    angularInput (launch s t u v (code x (atScale (Labels.ratios y) ρ (u*v)) 0)) w.c.fst := by
  let m := atScale (Labels.ratios y) ρ (u*v)
  let r := angularRow (launch s t u v (code x m 0)) w.c.fst
  let j := TrivSqZeroExt.inlHom K K
  let d := direction y ρ B
  let o := (peakBi d)
  have dn := A.valuation.ne_zero_iff.mp (h.odd.trans_ne one_ne_zero)
  have yn := A.valuation.ne_zero_iff.mp (h.top.trans_ne one_ne_zero)
  have er : FiniteLayer.vary r d=peakRegularRow w :=
    angular_decode s t u v ρ x (Labels.ratios y) (peakRegularRow w) d dn h.unit nz e
  have ew : FiniteLayer.vary (mapInput (rat j) r) o=w := row_at w h.data.pure r d er
  have ey : Direction.labels (j ∘ targetWord (FiniteLayer.pack (u*v) 0 x m)) o=
      peakHalfLabels (ρ^2) B (secondDualTargetLabels y) :=
    polar_to_regular y yn (ρ^2) B ρ (u*v) rfl nz 0 x d dn rfl
  refine angular_solve s t u v x m w.c.fst d dn ?_
  intro i
  change rows (NormalB.target (Direction.labels (j ∘ targetWord (FiniteLayer.pack (u*v) 0 x m)) o))
    (FiniteLayer.vary (mapInput (rat j) r) o) i=0
  rw [ey,ew,h.data.solve,Pi.zero_apply]

theorem witness [Algebra ℚ A] [CharZero (ResidueField A)] (s t : Side) (u v : A)
    (hu : A.valuation (u:K)<1) (ge : A.valuation ρ≤A.valuation ((u:K)*(v:K))) (x : Fin 9→A)
    (e : Spans ρ B y w ((u:K)*(v:K)) (depth s t (u:K) (v:K)) (slope s t (u:K) (v:K))
      (A.subtype ∘ x)) :
    ∃ k : ℕ→A,
      AngularWitness (rat A.subtype) (rat (IsLocalRing.residue A)) s t u v k w.c.fst ∧
      IsLocalRing.residue A ∘ k=code (IsLocalRing.residue A ∘ x) (red A ∘ atScale (Labels.ratios y) ρ ((u:K)*(v:K))) 0 := by
  let z := (u:K)*(v:K)
  have pos := (A.valuation.pos_iff.mpr h.scale).trans_le ge
  have nz : z≠0 := A.valuation.pos_iff.mp pos
  have l (i : Fin 31) : A.valuation (atScale (Labels.ratios y) ρ z i)≤1 := by
    rw [atScale,map_mul,map_pow,map_div₀]
    exact (mul_le_of_le_one_right zero_le (h.ratio_bound i)).trans
      (pow_le_one₀ zero_le ((div_le_one₀ pos).mpr ge))
  let m (i : Fin 31) := liftTo A _ (l i)
  have cn : w.c.fst≠0 := A.valuation.pos_iff.mp (zero_lt_one.trans h.pole)
  have c : A.valuation w.c.fst⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ h.pole
  refine ⟨code x m 0,⟨A.subtype_injective,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz,
    rfl,rfl,((reduction A).kernel u).mp hu,⟨liftTo A _ c.le,inv_mul_cancel₀ cn,
    ((reduction A).kernel _).mp c⟩,?_⟩,?_⟩
  · rw [advanced]
    change angularInput (launch s t (u:K) (v:K) (A.subtype ∘ code x m 0)) w.c.fst
    rw [code_map,map_zero]
    exact angular h s t (u:K) (v:K) nz (A.subtype ∘ x) e
  have r : IsLocalRing.residue A ∘ m=red A ∘ atScale (Labels.ratios y) ρ z := funext fun i => (red_of (m i)).symm
  rw [code_map,map_zero,r]

#print axioms ratio_bound
#print axioms angular
#print axioms witness
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
