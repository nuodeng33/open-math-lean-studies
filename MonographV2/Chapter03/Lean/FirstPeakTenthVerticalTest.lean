import FirstPeakTenthVerticalLift
import FirstPeakTenthVerticalMatch

/-! Read both freely chosen normalizations, retaining x up to the instant when the scaled product is proved integral. -/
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

def scalars (u : K) (w : RowInput K) (b e : K) : ℕ → K
  | 1 => w.d
  | 2 => w.f
  | 3 => w.t
  | 4 => b
  | 5 => e
  | 6 => u
  | 7 => w.b
  | 8 => w.g
  | _ => 0

def vectors (u : K) (w : RowInput K) (b e : K) : ℕ → DualNumber K :=
  jets (scalars u w b e)
def divisionAt (u : K) (w : RowInput K) (b e : K) := node (vectors u w b e)

variable {u a b l k e : K} {w : RowInput K}

theorem read_test (h : test u w a b l k e) (ha : w.a=1) (hs : w.s=0) (hr : w.r=0) :
    let d := divisionAt u w b e
    let v := {raw (vectors u w b e) with x:=φ w.x,u:=φ w.u}
    assemble d v 0 (φ a) (φ b) (φ l) (φ k) (φ e)=0 := by
  let x := vectors u w b e
  let v := {raw x with x:=φ w.x,u:=φ w.u}
  have y : φ ∘ single u=single (φ u) := by funext i;by_cases eq29 : i.val=29 <;> simp [single,eq29]
  have t : poly x Y=X^32+C (ε*φ u)*X^29 := target x (jets_nil _)
  have r : {twist (mapInput (rat φ) w) ε with c:=0}=v := by
    change (⟨φ w.a,ε*φ w.b,φ w.d,φ w.f,ε*φ w.g,φ w.x,
      φ w.t,φ w.u,0,φ w.s,ε*φ w.r⟩ : RowInput (DualNumber K))=_
    rw [ha,hs,hr,map_zero,mul_zero,map_one]
    rfl
  change family (φ ∘ single u) (mapInput (rat φ) w) 0 0 (φ a) (φ b) (φ l) (φ k) (φ e) ε=0 at h
  have same : assemble (trial (poly x Y) v 0)
      (twist (mapInput (rat φ) w) ε) 0 (φ a) (φ b) (φ l) (φ k) (φ e)=
      assemble (trial (poly x Y) v 0) v 0 (φ a) (φ b) (φ l) (φ k) (φ e) := rfl
  rw [family,y,square_label,←t,mul_zero,equations,r,same] at h
  exact h

theorem columns (u : K) (w : RowInput K) (b e : K) (ha : w.a=1) :
    let d := divisionAt u w b e
    d.H=ε*φ (-5*(3*u-8*w.b)) ∧ d.J=ε*φ (J 1 u w.b w.d 0) ∧
      d.N=ε*φ (N 1 u w.b w.d w.f w.g) ∧ d.L.coeff 6=φ w.f ∧ d.L.coeff 5=ε*φ w.g := by
  let x := vectors u w b e
  have t : poly x Y=yTop u := target x (jets_nil _)
  have z := recover w u 0
  dsimp only at z
  have a : Head.raw (headWord w.a u w.b w.d w.f w.g 0)={raw x with t:=0} := by
    rw [ha]
    change (⟨φ 1,ε*φ w.b,φ w.d,φ w.f,ε*φ w.g,0,0,0,0,0,0⟩ : RowInput (DualNumber K))=_
    rw [map_one];rfl
  unfold point at z
  rw [a,ha,map_zero,mul_zero,mul_one,←t] at z
  have f : (L 6).read x=φ w.f :=
    (Expr.eq_of_agrees x (jets_nil _) (by decide +kernel :
      Expr.agrees 1 (L 6) (letter 1)=true)).trans (letter_read x (by decide))
  have g : (L 5).read x=ε*φ w.g := by
    rw [Expr.eq_of_agrees x (jets_nil _) (by decide +kernel :
      Expr.agrees 1 (L 5) (eps*letter 7)=true),Expr.read_mul,eps_read,
      letter_read x (by decide : 7<42)]
    rfl
  rw [colL x (jets_nil _)] at f g
  exact ⟨z.1,z.2.1,z.2.2,f,g⟩

def Upper (u : K) (w : RowInput K) (b e : K) :=
  let d := divisionAt u w b e
  d.N=0 ∧ coefficient d 6=0 ∧ coefficient d 5=0 ∧ coefficient d 3=0

theorem first (h : test u w a b l k e) (ha : w.a=1) (hs : w.s=0) (hr : w.r=0) :
    Upper u w b e := by
  let d := divisionAt u w b e
  have g := read_test h ha hs hr
  have r : 0*d.seventh+d.N=0 := congrFun g 0
  rw [zero_mul,zero_add] at r
  have p (i : ℕ) (m : part d 0 i=0) : coefficient d i=0 := by
    rw [part,zero_mul,zero_add,show d.P=0 from rfl,mul_zero,ite_self,add_zero] at m
    exact m
  exact ⟨r,p 6 (congrFun g 1),p 5 (congrFun g 2),p 3 (congrFun g 3)⟩

theorem read_first (h : Upper u w b e) :
    let x := scalars u w b e
    Integer.read x row0=0 ∧ Integer.read x row1=0 ∧
      Integer.read x row2=0 ∧ Integer.read x row3=0 := by
  let x := scalars u w b e
  refine ⟨integer0 x ?_,integer1 x ?_,integer2 x ?_,integer3 x ?_⟩
  · rw [colN _ (jets_nil x)];exact h.1
  · rw [colSlope _ (jets_nil x)];exact h.2.1
  · rw [colSlope _ (jets_nil x)];exact h.2.2.1
  rw [colSlope _ (jets_nil x)];exact h.2.2.2

#print axioms read_test
#print axioms columns
#print axioms first
#print axioms read_first
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
