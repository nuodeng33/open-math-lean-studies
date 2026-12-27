import FirstPeakLowSlots
import FirstPeakEdges
import FirstPeakCubeSlots
import FirstPeakNinthCorrection

/-! Residue calculations on the two axes at an unbounded quartic. All linear displacements are retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] (w : RowInput K)

theorem tiny_direction (p s r : K)
    (eq :
      let d := trial ((X:K[X])^32) w p
      cut d.V 6 (cube d.W 1 s r)=0 ∧ cut d.V 5 (cube d.W 1 s r)=0) :
    s= -8*w.a/3 ∧ r= -8*w.b/3 := by
  have y := zone w p
  obtain ⟨_,a,b,_⟩ := cube_slots y.octic y.fourth 1 s r
  obtain ⟨x,z,u,v⟩ := Head.edges w p
  obtain ⟨e,j⟩ := eq
  rw [a,x,u] at e
  rw [b,z,v] at j
  constructor
  · linear_combination e/3
  linear_combination j/3

theorem thick_exclusion (b : K)
    (axis : (w.b=0 ∧ w.g≠0) ∨ (w.a=0 ∧ w.b=1))
    (eq :
      let d := trial ((X:K[X])^32) w 0
      ∀ i : ℕ, i=6 ∨ i=5 ∨ i=3 →
        b*cut d.V i (cube d.W 1 0 0)=cut d.V i (column d 0 1 0 0)) : False := by
  let d := trial ((X:K[X])^32) w 0
  have y := zone w 0
  obtain ⟨_,a,c,e⟩ := cube_slots y.octic y.fourth 1 0 0
  obtain ⟨m,n,t⟩ := plain y
  obtain ⟨x,z,u,v⟩ := Head.edges w 0
  rcases axis with ⟨hb,hg⟩|⟨ha,hb⟩
  · have r := eq 5 (by decide)
    rw [c,n,z,v,hb] at r
    change _= -2*w.g at r
    exact hg (by linear_combination r/2)
  have r := eq 6 (by decide)
  rw [a,m,x,u,ha] at r
  change _= -2*w.f at r
  have f : w.f=0 := by linear_combination r/2
  have j := (Head.main w 0).2.1
  change d.L.coeff 3-d.W.coeff 2*w.g-d.W.coeff 1*w.f=_ at j
  change d.W.coeff 2=_ at u
  rw [u,ha,hb,f] at j
  have q := eq 3 (by decide)
  have h3 := (Head.subsidiary w 0).1
  rw [e,t,h3,u,ha] at q
  change _=0-2*d.L.coeff 3 at q
  have bad : (40:K)=0 := by linear_combination 2*j-q
  norm_num at bad

theorem ninth_limit (p r c : K) (ha : w.a=0) (hb : w.b=1)
    (hz : r= -8/3) (h10 : 0= -w.f+r^2) (hp : p=0 ∨ p= -40)
    (h7 :
      let d := trial ((X:K[X])^32) w p
      cut d.V 7 (bottom d 0 1 0 r)+c*cut d.V 7 (column d 0 1 0 r)=0) : False := by
  let d := trial ((X:K[X])^32) w p
  have y := zone w p
  obtain ⟨x,z,u,v⟩ := Head.edges w p
  dsimp only at h7
  rw [bottom7 y,column7 y,x,z,u,v,ha,hb] at h7
  change r^2*(-2*1)-2*r*w.f+p-(d.L.coeff 3+3*0*w.g+3*1*w.f)+c*(2*r*(-2*0))=0 at h7
  have j := (Head.main w p).2.1
  change d.L.coeff 3-d.W.coeff 2*w.g-d.W.coeff 1*w.f=_ at j
  change d.W.coeff 2=_ at u
  change d.W.coeff 1=_ at v
  rw [u,v,ha,hb] at j
  apply Correction.contradiction hz h10 (j:=d.L.coeff 3-3*w.f) _ _ hp
  · linear_combination -h7+2*h10
  linear_combination j

#print axioms tiny_direction
#print axioms thick_exclusion
#print axioms ninth_limit
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
