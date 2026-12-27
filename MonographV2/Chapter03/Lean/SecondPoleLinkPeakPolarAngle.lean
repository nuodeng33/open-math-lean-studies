import SecondPoleLinkPeakPolarWitness
import SecondPoleLinkPeakJetCore
import FirstPeakLayerInitial

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakAngle (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc
open MF25.ReflectionSixthPacket.RatJet

/-- The signed odd slots are linear before division by either scale. -/
theorem plug_row {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ→R) (e : R) :
    data (plug v e)=FiniteLayer.vary (data (plug v 1)) e := by
  simp only [FiniteLayer.vary,data,PolarLayer.Calc.a,b,g,s,r,t,u,x,W29,PolarLayer.Calc.shift,
    Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,
    sym_eq _ 0 2 (by decide) (by decide),
    sym_eq _ 1 3 (by decide) (by decide),
    sym_eq _ 2 1 (by decide) (by decide),
    sym_eq _ 3 1 (by decide) (by decide),
    sym_eq _ 4 4 (by decide) (by decide),
    sym_eq _ 5 1 (by decide) (by decide),
    sym_eq _ 6 2 (by decide) (by decide),
    sym_eq _ 7 2 (by decide) (by decide),
    sym_eq _ 9 2 (by decide) (by decide),
    sym_eq _ 10 2 (by decide) (by decide),
    sym_eq _ 11 2 (by decide) (by decide),
    sym_eq _ 15 3 (by decide) (by decide)]
  apply rowInput_ext
  all_goals norm_num [plug]
  all_goals ring

variable {K : Type} [Field K] [CharZero K]

def angularRow (v : ℕ→K) (c : K) : RowInput K :=
  ⟨v 0^2*v 1+1/3*(2*(v 0^2*v 11)-v 0^2*v 12),
   v 0^3*v 2+2/5,v 0*v 3,1,v 0^4*v 5,v 0*v 6,
   v 0^2*v 7+1/18*(2*(v 0^2*v 11)-v 0^2*v 12),
   v 0^2*v 8+1/9*(2*(v 0^2*v 11)-v 0^2*v 12),
   c,v 0*v 4,v 0^2*v 10⟩

def angularData (v : ℕ→K) (c : K) : RowInput (DualNumber K) :=
  {data (angle v) with c:=TrivSqZeroExt.inlHom K K c}

theorem angular_data (v : ℕ→K) (c : K) :
    let j := TrivSqZeroExt.inlHom K K
    angularData v c=FiniteLayer.vary (mapInput (rat j) (angularRow v c))
      (peakBi (v 0^3)) := by
  let j := TrivSqZeroExt.inlHom K K
  let ε := peakBi (1:K)
  have ep : ε*j (v 0^3)=(peakBi (v 0^3)) := by
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    change 0*0+1*(v 0^3)=v 0^3
    rw [zero_mul,zero_add,one_mul]
  have es : plug (j ∘ v) 1=rat j ∘ plug v 1 := by
    funext i
    by_cases e : i=16
    · simp [plug,e]
    change plug (j ∘ v) 1 i=j (plug v 1 i)
    simp [plug,e]
  have c0 : full (plug v 1) c=FiniteLayer.vary (angularRow v c) (v 0^3) := by
    rw [coordinates]
    norm_num [plug,angularRow,FiniteLayer.vary]
  have c1 : angularData v c=FiniteLayer.vary (mapInput (rat j) (full (plug v 1) c)) ε := by
    change {data (plug (j ∘ v) ε) with c:=j c}=_
    rw [plug_row,es,←data_map]
    rfl
  rw [c1,c0,←ep]
  change FiniteLayer.vary (mapInput (rat j) (FiniteLayer.vary (angularRow v c) (v 0^3))) ε=
    FiniteLayer.vary (mapInput (rat j) (angularRow v c)) (ε*rat j (v 0^3))
  simp only [FiniteLayer.vary,mapInput,map_mul,mul_assoc]

theorem angular_constraints (v : ℕ→K) (c : K)
    (h : rows (NormalB.target (PolarLayer.Calc.labels (angle v))) (angularData v c)=0) :
    angularInput v c := by
  let j := TrivSqZeroExt.inlHom K K
  have p := complete (NormalB.target_top _) h rfl
  have e : (angularData v c).x=j (v 0*v 6) := by rw [angular_data];rfl
  have s0 : (angularData v c).s=j (v 0*v 4) := by rw [angular_data];rfl
  have r0 : (angularData v c).r=peakBi (v 0^3*(v 0^2*v 10)) := by
    rw [angular_data]
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    change 0*0+v 0^3*(v 0^2*v 10)=v 0^3*(v 0^2*v 10)
    rw [zero_mul,zero_add]
  have ec : (angularData v c).c=j c := rfl
  rw [e,s0,r0,ec,←map_mul] at p
  exact p

#print axioms plug_row
#print axioms angularRow
#print axioms angularData
#print axioms angular_data
#print axioms angular_constraints
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
