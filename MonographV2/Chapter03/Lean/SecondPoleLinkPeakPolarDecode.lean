import SecondPoleLinkPeakPolarAngle
import SecondPoleLinkPeakSixRange
import FirstPeakPoleLayerOuter
import FirstPeakPoleLayerApply

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 400000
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
  rw [FiniteLayer.family_map,a,b,f] at h0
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
    change (u*v)^3*1+0*0=(u*v)^3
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
    change (if targetIndex i.val=16 then peakBi (1:K) else j (L (targetIndex i.val)))=_
    rw [ite_eq_right ne]
    unfold L
    rw [code_tail _ _ _ _ _ _ _ _ le,code_slot _ _ _ _ a]
  rw [ite_eq_right a,ite_eq_right a,e0,e2,pack_slot,
    show FiniteLayer.pack (u*v) 0 x m 0=u*v from rfl]
  simp only [map_mul,map_pow]
  unfold FiniteLayer.weight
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
set_option maxHeartbeats 400000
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
