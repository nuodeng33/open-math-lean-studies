import FirstPeakTenthQuarticRelations
import FirstPeakTenthQuarticLift

/-! Read the four leading edge ratios and the three exact odd columns on the reciprocal endpoint. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
open Source.Calc RatJet
variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
theorem section_edges (x : ℕ → R) (hx : x 0^(1+1)=0) :
    let d := trial (X^32+C (x 0*x 1)*X^29) (Head.raw x) (x 0*x 6)
    d.A-2*d.k= -8*x 7 ∧ d.B-2*d.l=x 0*(3*x 1-8*x 2) ∧ d.l=x 0*(3*x 2-x 1) := by
  have a := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot Head.V 6-num 2*slot Head.W 2) ((zro-num 8)*letter 6)=true)
  have b := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot Head.V 5-num 2*slot Head.W 1)
      (eps*(num 3*letter 0-num 8*letter 1))=true)
  have l := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot Head.W 1) (eps*(num 3*letter 1-letter 0))=true)
  simp only [Expr.read_sub,Expr.read_mul,slot_read,←Head.v_eq x hx,←Head.w_eq x hx,
    num_read,zero_read,eps_read,letter_read x (by decide : 0<42),
    letter_read x (by decide : 1<42),letter_read x (by decide : 6<42),map_ofNat,zero_sub] at a b l
  dsimp only
  rw [←Head.target x hx,trial,Head.prefix_eq x hx]
  exact ⟨a,b,l⟩

variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => embed K
local notation "ε" => line K

def raw (w : RowInput K) (u p : K) :=
  {Head.raw (headWord w.a u w.b w.d w.f w.g p) with s:=φ w.s,r:=ε*φ w.r}
def node (w : RowInput K) (u p : K) := trial (yTop u) (raw w u p) (ε*φ p)

variable {u p a b : K} {w : RowInput K}

theorem assemble_test (h : test u w p a b) (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0) :
    Good (node w u p) ∧ assemble (node w u p) 0 (φ a) (φ b)=0 := by
  have y : φ ∘ single u=single (φ u) := by funext i;by_cases eq29 : i.val=29 <;> simp [single,eq29]
  have eq : twist (mapInput (rat φ) w) ε=raw w u p := by
    change (⟨φ w.a,ε*φ w.b,φ w.d,φ w.f,ε*φ w.g,φ w.x,φ w.t,φ w.u,
      φ w.c,φ w.s,ε*φ w.r⟩ : RowInput (DualNumber K))=_
    rw [x,t,v,c,map_zero];rfl
  change family (φ ∘ single u) (mapInput (rat φ) w) (φ p) 0 (φ a) (φ b) ε=0 at h
  rw [family,y,square_label,eq,equations] at h
  have yc : Centered (yTop u) 32 := by
    rw [yTop,←square_label]
    exact NormalB.target_top _
  exact ⟨sound yc (raw w u p) _,h⟩

theorem parameters (w : RowInput K) (u p : K) (ha : w.a=1) :
    let d := node w u p
    let l := 3*u-8*w.b
    d.A-2*d.k= -8 ∧ d.B-2*d.l=ε*φ l ∧ d.l=ε*φ (3*w.b-u) ∧
      d.H=ε*φ (-5*l) ∧ d.J=ε*φ (J 1 u w.b w.d p) ∧ d.N=ε*φ (N 1 u w.b w.d w.f w.g) := by
  let d := node w u p
  let v := headWord w.a u w.b w.d w.f w.g p
  obtain ⟨a,b,c⟩ := section_edges v (show v 0^(1+1)=0 from nil)
  change d.A-2*d.k= -8*φ w.a at a
  change d.B-2*d.l=ε*(3*φ u-8*φ w.b) at b
  change d.l=ε*(3*φ w.b-φ u) at c
  rw [ha,map_one,mul_one] at a
  obtain ⟨h,j,n⟩ := recover w u p
  change d.H=ε*φ (-5*w.a*(3*u-8*w.b)) at h
  change d.J=ε*φ (J w.a u w.b w.d p) at j
  change d.N=ε*φ (N w.a u w.b w.d w.f w.g) at n
  rw [ha,mul_one] at h
  rw [ha] at j n
  refine ⟨a,?_,?_,h,j,n⟩
  · simp only [map_sub,map_mul,map_ofNat]
    exact b
  simp only [map_sub,map_mul,map_ofNat]
  exact c

#print axioms section_edges
#print axioms assemble_test
#print axioms parameters
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
