import SecondPoleLinkPeakPolarWitness
import SecondPoleLinkPeakSixRange
import FirstPeakPoleLayerOuter
import FirstPeakPoleLayerApply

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
open FiniteLayer

/-- The signed odd slots are linear before division by either scale. -/
theorem plug_row {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ→R) (e : R) :
    data (plug v e)=FiniteLayer.vary (data (plug v 1)) e := by
  simp only [FiniteLayer.vary,data,a,b,g,s,r,t,u,x,W29,PolarLayer.Calc.shift,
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
  norm_num [plug]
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
    change 0*0+1*(v 0^3)=_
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
    dsimp only [angularData,angle]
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
  have e : (angularData v c).x=j (v 0*v 6) := by rw [angular_data]
  have s0 : (angularData v c).s=j (v 0*v 4) := by rw [angular_data]
  have r0 : (angularData v c).r=peakBi (v 0^3*(v 0^2*v 10)) := by
    rw [angular_data]
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    change 0*0+v 0^3*(v 0^2*v 10)=_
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
local instance localPeakDir (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]

theorem family_turn (m : Fin 31→K) (r : RowInput K) (d z : K) (hd : d≠0)
    (h : JetFinite.solved m r d) :
    JetFinite.solved m r z := by
  let j := TrivSqZeroExt.inlHom K K
  let φ := rat (finiteDualScaleMap (RingHom.id K) (z/d))
  have e (a : K) : φ (rat j a)=rat j a := TrivSqZeroExt.ext rfl (mul_zero _)
  have a : φ ∘ (j ∘ m)=j ∘ m := funext (fun i=>e (m i))
  have b : mapInput φ (mapInput (rat j) r)=mapInput (rat j) r := by
    simp only [mapInput,e]
  have f : φ (peakBi d)=peakBi z := TrivSqZeroExt.ext rfl (div_mul_cancel₀ _ hd)
  intro i
  have h0 : φ (FiniteLayer.family (j ∘ m) (mapInput (rat j) r) (peakBi d) i)=0 :=
    (congrArg φ (h i)).trans (map_zero _)
  rw [family_map,a,b,f] at h0
  exact h0

omit [CharZero K] in
theorem angular_labels (s t : Side) (u v : K) (x : Fin 9→K) (m : Fin 31→K) :
    let L := launch s t u v (code x m 0)
    let j := TrivSqZeroExt.inlHom K K
    PolarLayer.Calc.labels (angle L)=Direction.labels
      (j ∘ targetWord (FiniteLayer.pack (u*v) 0 x m)) (peakBi ((u*v)^3)) := by
  let L := launch s t u v (code x m 0)
  let j := TrivSqZeroExt.inlHom K K
  have ez : L 0=u*v := start s t u v _ rfl
  have e0 : angle L 0=j (u*v) := congrArg j ez
  have e1 : angle L 0^3*angle L 16=peakBi ((u*v)^3) := by
    rw [e0,←map_pow]
    apply TrivSqZeroExt.ext
    · exact mul_zero _
    change (u*v)^3*1+0*0=_
    rw [mul_one,mul_zero,add_zero]
  funext i
  change PolarLayer.Calc.labels (angle L) i=Direction.labels
    (j ∘ targetWord (FiniteLayer.pack (u*v) 0 x m)) (peakBi ((u*v)^3)) i
  rw [PolarLayer.Calc.labels,e1,Direction.labels,Function.comp_apply,targetWord]
  by_cases a : i.val=29
  · simp [a]
  have le : 11≤targetIndex i.val := by unfold targetIndex;split_ifs <;> omega
  have ne : targetIndex i.val≠16 := by unfold targetIndex;split_ifs <;> omega
  have e2 : angle L (targetIndex i.val)=j (m i) := by
    rw [angle,plug,ite_eq_right ne,Function.comp_apply]
    unfold L
    rw [code_tail _ _ _ _ _ _ _ _ le,code_slot _ _ _ _ a]
  rw [ite_eq_right a,ite_eq_right a,e0,e2,pack_slot,map_mul,map_pow]
  unfold weight
  split <;> rfl

theorem angular_solve (s t : Side) (u v : K) (x : Fin 9→K) (m : Fin 31→K) (c d : K)
    (hd : d≠0)
    (h : JetFinite.solved (targetWord (FiniteLayer.pack (u*v) 0 x m))
      (angularRow (launch s t u v (code x m 0)) c) d) :
    angularInput (launch s t u v (code x m 0)) c := by
  apply angular_constraints
  rw [angular_labels,angular_data,start s t u v _ rfl]
  exact funext (family_turn _ _ _ ((u*v)^3) hd h)

#print axioms family_turn
#print axioms angular_labels
#print axioms angular_solve
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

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
local instance localPeakDecode (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]

def pivot (ρ : K) (m : Fin 31→K) := ρ^2*(2*m 30-m 27)
def relocate (ρ : K) (m : Fin 31→K) (D : K) (w : RowInput K) (i : Fin 9) :=
  entries w D i-pivot ρ m*(![(1/3:K),0,0,0,0,0,1/18,1/9,0] i)
def Reaches (ρ : K) (m : Fin 31→K) (D : K) (w : RowInput K)
    (z d b : K) (x : Fin 9→K) : Prop :=
  ∀ i, relocate ρ m D w i=rates z d b i*x i

omit [CharZero K] in
theorem angular_shift (s t : Side) (u v ρ : K) (x : Fin 9→K) (m : Fin 31→K) (hz : u*v≠0) :
    let L := launch s t u v (code x (atScale m ρ (u*v)) 0)
    2*(L 0^2*L 11)-L 0^2*L 12=pivot ρ m := by
  dsimp only
  rw [start _ _ _ _ _ rfl,code_tail _ _ _ _ _ _ _ 11 (by decide),
    code_tail _ _ _ _ _ _ _ 12 (by decide)]
  change 2*((u*v)^2*((ρ/(u*v))^2*m 30))-(u*v)^2*((ρ/(u*v))^2*m 27)=_
  rw [←mul_assoc ((u*v)^2),←mul_assoc ((u*v)^2),←mul_pow,mul_div_cancel₀ _ hz,pivot]
  ring

omit [CharZero K] in
theorem angular_decode (s t : Side) (u v ρ : K) (x : Fin 9→K) (m₀ : Fin 31→K)
    (w : RowInput K) (D : K) (odd : D≠0) (hf : w.f=1) (hz : u*v≠0)
    (e : Reaches ρ m₀ D w (u*v) (depth s t u v) (slope s t u v) x) :
    let y := atScale m₀ ρ (u*v)
    FiniteLayer.vary (angularRow (launch s t u v (code x y 0)) w.c) D=w := by
  let y := atScale m₀ ρ (u*v)
  let L := launch s t u v (code x y 0)
  let δ := depth s t u v
  have a : w.a-(pivot ρ m₀)*(1/3)=δ^2*x 0 := e 0
  have b : w.b/D-2/5-(pivot ρ m₀)*0=slope s t u v*x 1 := e 1
  have d : w.d-(pivot ρ m₀)*0=δ*x 2 := e 2
  have r : w.s-(pivot ρ m₀)*0=δ*x 3 := e 3
  have g : w.g/D-(pivot ρ m₀)*0=(u*v)^4*x 4 := e 4
  have l : w.x-(pivot ρ m₀)*0=δ*x 5 := e 5
  have q : w.t-(pivot ρ m₀)*(1/18)=δ^2*x 6 := e 6
  have m : w.u-(pivot ρ m₀)*(1/9)=δ^2*x 7 := e 7
  have n : w.r/D-(pivot ρ m₀)*0=δ^2*x 8 := e 8
  simp only [mul_zero,sub_zero] at b d r g l n
  have sq (i : ℕ) (hi : i=1 ∨ i=7 ∨ i=8 ∨ i=10) :
      (u*v)^2*L i=δ^2*code x y (0:K) i := by
    apply code_factor
    intro p
    rcases hi with rfl|rfl|rfl|rfl <;> cases p <;> rfl
  have lin (i : ℕ) (hi : i=3 ∨ i=4 ∨ i=6) : (u*v)*L i=δ*code x y (0:K) i := by
    simpa only [pow_one] using code_factor s t u v x y (0:K) i 1
      (by intro p;rcases hi with rfl|rfl|rfl <;> cases p <;> rfl)
  have f : L 5=x 4 := by
    have k (p : Side) : Weighted.degree p 5=0 := by cases p <;> rfl
    unfold L
    rw [launch,advance,k,k,pow_zero,pow_zero,one_mul,one_mul]
    rfl
  have oa : (u*v)^2*L 1+1/3*(pivot ρ m₀)=w.a := by
    rw [sq 1 (by decide)]
    change δ^2*x 0+_ = _
    rw [←a];ring
  have oq : (u*v)^2*L 7+1/18*(pivot ρ m₀)=w.t := by
    rw [sq 7 (by decide)]
    change δ^2*x 6+_ = _
    rw [←q];ring
  have om : (u*v)^2*L 8+1/9*(pivot ρ m₀)=w.u := by
    rw [sq 8 (by decide)]
    change δ^2*x 7+_ = _
    rw [←m];ring
  have ol : (u*v)^2*L 10=w.r/D := (sq 10 (by decide)).trans n.symm
  have od : (u*v)*L 3=w.d := (lin 3 (by decide)).trans d.symm
  have os : (u*v)*L 4=w.s := (lin 4 (by decide)).trans r.symm
  have ox : (u*v)*L 6=w.x := (lin 6 (by decide)).trans l.symm
  have ob : (u*v)^3*L 2=slope s t u v*x 1 := code_slope _ _ _ _ _ _ _
  have es : 2*(L 0^2*L 11)-L 0^2*L 12=pivot ρ m₀ := angular_shift _ _ _ _ _ _ _ hz
  have ez : L 0=u*v := start s t u v _ rfl
  change FiniteLayer.vary (angularRow L w.c) D=w
  dsimp only [FiniteLayer.vary,angularRow]
  rw [es,ez,oa,oq,om,ob,←b,sub_add_cancel,od,os,ox,ol,f,←g,
    mul_div_cancel₀ _ odd,mul_div_cancel₀ _ odd,mul_div_cancel₀ _ odd,←hf]

#print axioms pivot
#print axioms relocate
#print axioms Reaches
#print axioms angular_shift
#print axioms angular_decode
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite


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
    angular_decode s t u v ρ x _ _ d dn h.unit nz e
  have ew : FiniteLayer.vary (mapInput (rat j) r) o=w := row_at w h.data.pure _ _ er
  have ey : Direction.labels (j ∘ targetWord (FiniteLayer.pack (u*v) 0 x m)) o=
      peakHalfLabels (ρ^2) B (secondDualTargetLabels y) :=
    polar_to_regular y yn _ B ρ (u*v) rfl nz _ _ d dn rfl
  apply angular_solve s t u v x m _ d dn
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
    exact angular h s t _ _ nz _ e
  have r : IsLocalRing.residue A ∘ m=red A ∘ atScale (Labels.ratios y) ρ z := funext fun i => (red_of (m i)).symm
  rw [code_map,map_zero,r]

#print axioms ratio_bound
#print axioms angular
#print axioms witness
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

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
local instance localPeakOuter (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]
variable [Algebra PencilField K]
namespace Physical
variable {A : ValuationSubring K} {ρ B : K} {y : Fin 31→K} {w : RowInput (DualNumber K)}
    (h : Physical A y ρ B w)
include h
variable (hc : CenteredAtZero A.valuation)
include hc

theorem position_small (i : Fin 9) : A.valuation (position ρ B y w i)<1 := by
  have y30 : A.valuation (Labels.ratios y 30)≤1 := h.ratio_bound 30
  have n : A.valuation (Labels.ratios y 27)≤1 := h.ratio_bound 27
  have t : A.valuation (pivot ρ (Labels.ratios y))<1 := by
    rw [pivot,two_mul]
    exact Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le h.small (by decide))
      (A.valuation.map_sub_le (A.valuation.map_add_le y30 y30) n)
  refine A.valuation.map_sub_lt (h.low i) (Six.small_times _ t ?_)
  have u (k : ℕ) (ne : k≠0) : A.valuation (1/(k:K))≤1 := by
    have m := hc.integer_unit k ne
    rw [map_div₀,map_one,m,div_one]
  have z : A.valuation 0≤1 := by rw [map_zero];exact zero_le
  fin_cases i
  · simpa using u 3 (by decide)
  · exact z
  · exact z
  · exact z
  · exact z
  · exact z
  · simpa using u 18 (by decide)
  · simpa using u 9 (by decide)
  exact z


#print axioms position_small

theorem outer {z : K} (hz : A.valuation ρ≤A.valuation z) (lt : A.valuation z<1)
    (x : Fin 9 → A) (e : Lift.Reduction.Represents A.subtype grades (position ρ B y w) z x) :
    ∀ i, IsLocalRing.residue A (x i)=0 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A z lt.le
  have eq : (a:K)*((1:A):K)=z := mul_one z
  have r : Spans ρ B y w ((a:K)*((1:A):K))
      (depth .outer .outer (a:K) ((1:A):K)) (slope .outer .outer (a:K) ((1:A):K))
      (A.subtype ∘ x) := by
    change Spans ρ B y w (z*1) (z^1*1^1) (z^3*1^3) _
    simp only [pow_one,one_pow,mul_one]
    intro i
    have g : rates z z (z^3) i=z^grades i := by
      fin_cases i <;> first | rfl | exact (pow_one _).symm
    rw [g]
    exact e i
  obtain ⟨k,hk,f⟩ := witness h .outer .outer a 1 lt (by rw [eq];exact hz) x r
  have m : allZero (IsLocalRing.residue A ∘ k) := angular_outer_result hk
  rw [f] at m
  obtain ⟨p,q,d,s,g,l,t,u,b⟩ := m
  intro j
  fin_cases j
  · exact p
  · exact q
  · exact d
  · exact s
  · exact g
  · exact l
  · exact t
  · exact u
  exact b

theorem outer_strict [IsAlgClosed K] :
    ∀ i, A.valuation (position ρ B y w i)<A.valuation ρ^grades i := by
  obtain ⟨x,e⟩ := (reduction A).force grades positive (position ρ B y w) (position_small h hc)
    ρ h.scale (fun _ ge lt u r => outer h hc ge.le lt u r)
  have q := outer h hc le_rfl h.small x e
  intro i
  rw [e i,map_mul,map_pow]
  exact mul_lt_of_lt_one_right (pow_pos (A.valuation.pos_iff.mpr h.scale) _)
    (((reduction A).kernel _).mpr (q i))

#print axioms outer
#print axioms outer_strict
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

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
local instance localPeakBands (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]
namespace Physical
variable {A : ValuationSubring K} {ρ B : K} {y : Fin 31→K} {w : RowInput (DualNumber K)}
    (h : Physical A y ρ B w)
include h
variable [CharZero (ResidueField A)] (gen : Generic (red A ∘ Labels.ratios y))
include gen

theorem along [Algebra ℚ A] (s t : Side) (u v : A)
    (hu : A.valuation (u:K)<1) (e : (u:K)*(v:K)=ρ)
    (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (depth s t (u:K) (v:K)) (slope s t (u:K) (v:K)) (A.subtype ∘ x)) :
    ∃ k : ℕ → A,
      AngularWitness (rat A.subtype) (rat (IsLocalRing.residue A)) s t u v k w.c.fst ∧
      linearForm (IsLocalRing.residue A (k 11)) (IsLocalRing.residue A (k 12)) (IsLocalRing.residue A (k 13)) (IsLocalRing.residue A (k 14))≠0 ∧
      IsLocalRing.residue A ∘ k=code (IsLocalRing.residue A ∘ x) (red A ∘ Labels.ratios y) 0 := by
  obtain ⟨k,r,m⟩ := witness h s t u v hu (by rw [e]) x (by rw [e];exact hx)
  have tag : atScale (Labels.ratios y) ρ ρ=Labels.ratios y := by
    funext i
    rw [atScale,div_self h.scale,one_pow,one_mul]
  rw [e,tag] at m
  refine ⟨k,r,?_,m⟩
  change linearForm ((IsLocalRing.residue A ∘ k) 11) ((IsLocalRing.residue A ∘ k) 12)
    ((IsLocalRing.residue A ∘ k) 13) ((IsLocalRing.residue A ∘ k) 14)≠0
  rw [m]
  exact gen.linear

variable [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
include hc

theorem band_zero {δ u v : K} {s t : Side} (p : Band A.valuation ρ δ s t u v)
    (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (depth s t u v) (slope s t u v) (A.subtype ∘ x)) :
    ∀ i, i≠1 ∨ A.valuation ρ^2<A.valuation δ → IsLocalRing.residue A (x i)=0 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ p.top.le
  let b := liftTo A _ p.lower
  obtain ⟨k,r,l,m⟩ := along h gen s t a b p.top p.physical x hx
  have zero : A.valuation v<1 → IsLocalRing.residue A b=0 := ((reduction A).kernel b).mp
  have id : v=1 → b=1 := fun e => Subtype.ext e
  have pair : vanishing (IsLocalRing.residue A ∘ k) ∧
      (A.valuation ρ^2<A.valuation δ → IsLocalRing.residue A (k 2)=0) := by
    rcases p.choice with ⟨rfl,rfl,j⟩|⟨rfl,rfl,j,f⟩
    · rcases j with j|⟨j,f⟩
      · obtain ⟨o,d⟩ := angular_first_band r true (zero j) l
        exact ⟨o,fun _ => d rfl⟩
      exact ⟨(angular_first_band r false (by change IsLocalRing.residue A b=1;rw [id j,map_one]) l).1,fun z => (f.not_gt z).elim⟩
    rcases j with j|j
    · exact ⟨angular_second_band r (zero j) l,fun z => (f.not_gt z).elim⟩
    rw [id j] at r
    have eta : (IsLocalRing.residue A ∘ k) 16=0 := by rw [m];rfl
    have rel : relation (IsLocalRing.residue A ∘ k)=0 := angular_final_band r eta l
    rw [m] at rel
    exact (gen.excluded _ rel).elim

  change vanishing (IsLocalRing.residue A ∘ k) ∧
    (A.valuation ρ^2<A.valuation δ → (IsLocalRing.residue A ∘ k) 2=0) at pair
  rw [m] at pair
  obtain ⟨⟨z,d,f,g,n,o,q,j⟩,y⟩ := pair
  intro i hi
  fin_cases i
  · exact z
  · exact y (hi.resolve_left (not_not.mpr rfl))
  · exact d
  · exact f
  · exact g
  · exact n
  · exact o
  · exact q
  exact j

theorem no_terminal (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (ρ^4) (ρ^6) (A.subtype ∘ x)) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ h.small.le
  obtain ⟨k,r,l,m⟩ := along h gen .inner .meeting a 1 h.small (mul_one _) x
    (by change Spans ρ B y w ρ (ρ^4*1^2) (ρ^6*1^6) _;rw [one_pow,one_pow,mul_one,mul_one];exact hx)
  have eta : (IsLocalRing.residue A ∘ k) 16=0 := by rw [m];rfl
  have rel : relation (IsLocalRing.residue A ∘ k)=0 := angular_final_band r eta l
  rw [m] at rel
  exact gen.excluded _ rel

#print axioms along
#print axioms band_zero
#print axioms no_terminal

theorem smaller [IsAlgClosed K] {δ : K}
    (lo : A.valuation (ρ^4)<A.valuation δ) (x : Fin 9 → A)
    (e : Lift.Reduction.Represents A.subtype grades (masked A.valuation ρ (position ρ B y w)) δ x)
    (i : Fin 9) : IsLocalRing.residue A (x i)=0 := by
  have dp : 0<A.valuation δ := zero_le.trans_lt lo
  have below (j : Fin 9) :
      A.valuation (masked A.valuation ρ (position ρ B y w) j)≤A.valuation δ^grades j := by
    rw [e j,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x j))
  apply ((reduction A).kernel _).mp
  apply (mul_lt_mul_iff_right₀ (pow_pos dp (grades i))).mp
  rw [mul_one,←map_pow,←map_mul,←e i,map_pow]
  by_cases m : included A.valuation ρ (position ρ B y w) i
  swap
  · rw [masked,ite_eq_right m,map_zero]
    exact pow_pos dp _
  rw [masked,ite_eq_left m]
  have first := outer_strict h hc
  rcases le_or_gt (A.valuation ρ) (A.valuation δ) with large|small
  · exact (first i).trans_le (pow_le_pow_left₀ zero_le large _)
  rw [map_pow] at lo
  obtain ⟨s,t,u,v,r⟩ := pick_band A.valuation ρ δ h.scale h.small lo.le small
  obtain ⟨y,rep⟩ := realize (A:=A) (position ρ B y w) r.size r.ninth h.scale
    (A.valuation.pos_iff.mp dp) (cover (first 4) below)
  have active : i≠1 ∨ A.valuation ρ^2<A.valuation δ := by
    by_cases z : i=1
    swap
    · exact Or.inl z
    right
    have q := below i
    rw [masked,ite_eq_left m] at q
    have lt := (m.2 z).trans_le q
    subst i
    by_contra! h'
    apply lt.not_ge
    change A.valuation δ^3≤_
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le h' _
  have van := band_zero h gen hc r y rep i active
  have k : quota (A.valuation ρ) (A.valuation δ) i=A.valuation δ^grades i := by
    rw [quota,ite_eq_right m.1]
    by_cases a : i=1
    swap
    · rw [ite_eq_right a]
    have lt := active.resolve_left (not_not.mpr a)
    have g : A.valuation ρ^6≤A.valuation δ^3 := by
      rw [show (6:ℕ)=2*3 from rfl,pow_mul]
      exact pow_le_pow_left₀ zero_le lt.le _
    rw [ite_eq_left a,max_eq_left g,a]
    rfl
  rw [rep i,map_mul,quota_eq _ _ _ _ r.size r.ninth,k]
  exact mul_lt_of_lt_one_right (pow_pos dp _) (((reduction A).kernel _).mpr van)

#print axioms smaller

theorem forbidden [IsAlgClosed K] : False := by
  have small (i : Fin 9) : A.valuation (masked A.valuation ρ (position ρ B y w) i)<1 := by
    rw [masked]
    split
    · exact position_small h hc i
    rw [map_zero]
    exact zero_lt_one
  obtain ⟨x,e⟩ := (reduction A).force grades positive (masked A.valuation ρ (position ρ B y w))
    small (ρ^4) (pow_ne_zero _ h.scale) (fun _ lo _ => smaller h gen hc lo)
  have bound (i : Fin 9) :
      A.valuation (masked A.valuation ρ (position ρ B y w) i)≤A.valuation (ρ^4)^grades i := by
    rw [e i,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x i))
  have b : A.valuation (ρ^6)=max (A.valuation (ρ^4)^3) (A.valuation ρ^6) := by
    rw [map_pow,map_pow,←pow_mul,max_eq_right]
    exact pow_le_pow_of_le_one zero_le h.small.le (by decide)
  obtain ⟨y,k⟩ := realize (A:=A) (d:=ρ^4) (position ρ B y w) rfl b h.scale
    (pow_ne_zero _ h.scale) (cover (outer_strict h hc 4) bound)
  exact no_terminal h gen hc y k


#print axioms forbidden
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
