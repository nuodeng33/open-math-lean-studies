import FirstPeakTenthVerticalTest
import FirstPeakTenthVerticalBeta
import FirstPeakTenthVerticalCert6
import FirstPeakTenthVerticalCert7
import FirstPeakTenthVerticalCert8

/-! All three regimes at infinity in the tenth unit. The unit and both scaled constants can specialize to zero without division. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Source.Calc RatJet Direction
namespace Vertical
set_option maxHeartbeats 16200000
set_option maxRecDepth 65000
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => embed K
local notation "ε" => line K

def basis (u : K) (w : RowInput K) : Prop :=
  Head w.d w.f u (3*u-8*w.b) w.g 0 (J 1 u w.b w.d 0) (N 1 u w.b w.d w.f w.g)

variable {u b e : K} {w : RowInput K} (z : basis u w) (ha : w.a=1) (hs : w.s=0) (hr : w.r=0)
include z ha hs hr

theorem unbounded_product (h : test u w 0 1 0 0 0) : False := by
  let x := scalars u w 1 0
  let d := divisionAt u w 1 0
  have r := read_test h ha hs hr
  have h4 : φ 0*d.projected 11-φ 1*d.H=0 := congrFun r 4
  have h5 : φ 0*d.seventh+φ 1*d.J=0 := congrFun r 5
  obtain ⟨hH,hJ,hN,_,_⟩ := columns u w 1 0 ha
  change d.H=_ at hH
  change d.J=_ at hJ
  change d.N=_ at hN
  rw [map_zero,map_one,zero_mul,one_mul,zero_sub,neg_eq_zero,hH] at h4
  rw [map_zero,map_one,zero_mul,one_mul,zero_add,hJ] at h5
  have l := (mul_eq_zero.mp (detect _ h4)).resolve_left (by norm_num)
  have j := detect _ h5
  have f := first h ha hs hr
  have n : N 1 u w.b w.d w.f w.g=0 := detect _ (hN.symm.trans f.1)
  have active : Head w.d w.f u (3*u-8*w.b) w.g 0 (J 1 u w.b w.d 0) (N 1 u w.b w.d w.f w.g) := z
  have a := active.psi
  have k := active.norm
  rw [j,l] at a
  have q : u=0 := by linear_combination -a/5
  have y : w.b=0 := by linear_combination (3*q-l)/8
  have nz : w.g≠0 := fun g => nontrivial active l g rfl j
  rw [l,q,n] at k
  have f0 := (mul_eq_zero.mp (show w.f*w.g=0 by linear_combination k/4)).resolve_right nz
  obtain ⟨_,r1,r2,r3⟩ := read_first f
  exact nz (erase_beta x f0 q y r1 r2 r3)

theorem unbounded_shift (sg : 15*w.d^2-3*w.d+4≠0) (h : test u w 1 b 0 0 1) : False := by
  let d := divisionAt u w b 1
  let v := {raw (vectors u w b 1) with x:=φ w.x,u:=φ w.u}
  have r := read_test h ha hs hr
  have step (i : ℕ) (y : finish d v (φ 0) (φ 0) (φ 1) i=0) : d.L.coeff i=0 := by
    rw [finish,map_zero,map_one,zero_mul,zero_mul,zero_add,zero_add,one_mul,
      show d.P=0 from rfl,ite_self,sub_zero] at y
    exact y
  obtain ⟨_,hJ,hN,h6,h5⟩ := columns u w b 1 ha
  have a := step 6 (congrFun r 6)
  have b5 := step 5 (congrFun r 7)
  have b3 := step 3 (congrFun r 8)
  have hG : d.G=0 := h5.symm.trans b5
  have hF : d.F=0 := h6.symm.trans a
  have h0 : d.J=0 := by rw [Division.J,hG,hF,b3,mul_zero,mul_zero,sub_zero,sub_zero]
  exact large_constant z sg (detect _ (h5.symm.trans b5)) rfl (detect _ (hJ.symm.trans h0))
    (detect _ (hN.symm.trans (first h ha hs hr).1))

theorem no_finite (hx : w.x=0) (h : test u w 1 b 1 b e) : False := by
  let x := scalars u w b e
  let d := divisionAt u w b e
  let v := {raw (vectors u w b e) with x:=φ w.x,u:=φ w.u}
  have r := read_test h ha hs hr
  have h4 : φ 1*d.projected 11-φ b*d.H=0 := congrFun r 4
  have h5 : φ 1*d.seventh+φ b*d.J=0 := congrFun r 5
  rw [map_one,one_mul] at h4 h5
  have step (i : ℕ) (q : finish d v (φ 1) (φ b) (φ e) i=0) :
      (last i).read (jets x)=0 := by
    have f : PolarLayer.drift d v i=PolarLayer.drift d (raw (jets x)) i := by
      have eq : v.x=0 := by change φ w.x=0;rw [hx,map_zero]
      rw [PolarLayer.drift,PolarLayer.drift,eq,show (raw (jets x)).x=0 from rfl]
    rw [finish,f,map_one,one_mul,show d.P=0 from rfl,ite_self,sub_zero] at q
    rw [colLast _ (jets_nil x)]
    exact q
  obtain ⟨r0,r1,r2,r3⟩ := read_first (first h ha hs hr)
  have rows : ZeroRows x := by
    refine ⟨r0,r1,r2,r3,integer4 x ?_,integer5 x ?_,integer6 x (step 6 (congrFun r 6)),
      integer7 x (step 5 (congrFun r 7)),integer8 x (step 3 (congrFun r 8))⟩
    · rw [Expr.read_sub,Expr.read_mul,row_eq _ (jets_nil x),colH _ (jets_nil x),
        letter_read _ (by decide : 3<42)]
      exact h4
    rw [Expr.read_add,Expr.read_mul,colSeven _ (jets_nil x),colJ _ (jets_nil x),
      letter_read _ (by decide : 3<42)]
    exact h5
  have f : u=0 := erase6 x rows
  have q : w.b=0 := erase7 x rows
  have g : w.g=0 := erase8 x rows
  have active : Head w.d w.f u (3*u-8*w.b) w.g 0 (J 1 u w.b w.d 0) (N 1 u w.b w.d w.f w.g) := z
  exact active.active.elim (fun j => j f) (fun k =>
    k.elim (fun j => j (by rw [f,q,mul_zero,mul_zero,sub_zero])) (fun j => j g))

#print axioms unbounded_product
#print axioms unbounded_shift
#print axioms no_finite
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
