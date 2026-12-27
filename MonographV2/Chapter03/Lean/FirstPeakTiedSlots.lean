import FirstPeakLowSlots
import FirstPeakResidueAxes

/-! Two seventh-slot identities correct for an unbounded constant-to-quartic ratio. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] {d : Division K}

theorem raw_seven (h : Zone d) (z t s r : K) :
    cut d.V 7 (column d z t s r)=
      2*s*d.V.coeff 5+2*r*d.V.coeff 6-z*(pOf d.Y d.T).coeff 7 := by
  have z' : column d z t s r=C (2*s)*(X^2*d.V)+C (2*r)*(X*d.V)-
      C z*pOf d.Y d.T-C (2*t)*d.L+C (t*d.P)*X^3 := by
    simp only [column,slope,B,h.P11,map_mul,map_ofNat]
    ring
  rw [z']
  have v7 : d.V.coeff 7=0 := h.octic.prev (by decide)
  have l7 : d.L.coeff 7=0 := coeff_eq_zero_above h.degree (by decide)
  rw [cut,v7,mul_zero,sub_zero,coeff_add,coeff_sub,coeff_sub,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_mul,l7,coeff_X_pow,
    ite_eq_right (by decide),mul_zero,mul_zero,sub_zero,add_zero]

theorem cancel_seven (h : Zone d) (z t c s r : K) :
    z*c*cut d.V 7 (column d z (z*t) (z*s) (z*r))=
    2*(z*c)*(z*s)*d.V.coeff 5+
      ((z*c)*(2*(z*r)-z*d.V.coeff 6*d.P))*d.V.coeff 6+
      (z^2*c*d.P)*(d.V.coeff 6*d.V.coeff 6-d.V.coeff 4)+z^2*c*d.N := by
  rw [raw_seven h,Division.N]
  ring

theorem tied_rows [CharZero K] (w : RowInput K) (v : K) (ha : w.a=1) (hb : w.b≠0)
    (eq :
      let d := trial ((X:K[X])^32) w 0
      ∀ i : ℕ, i=6 ∨ i=5 ∨ i=3 →
        v*cut d.V i (cube d.W 1 0 0)=cut d.V i (column d 0 1 0 0))
    (k :
      let d := trial ((X:K[X])^32) w 0
      cut d.V 7 (bottom d 0 1 0 0)+w.f*d.V.coeff 5+w.g*d.V.coeff 6=0) :
    w.f=0 ∧ w.g=0 ∧ (trial ((X:K[X])^32) w 0).L.coeff 3=0 := by
  let d := trial ((X:K[X])^32) w 0
  have y := zone w 0
  obtain ⟨_,a,c,e⟩ := cube_slots y.octic y.fourth 1 0 0
  obtain ⟨m,n,t⟩ := plain y
  obtain ⟨x,z,u,l⟩ := Head.edges w 0
  have q6 := eq 6 (by decide)
  have q5 := eq 5 (by decide)
  have q3 := eq 3 (by decide)
  have h3 := (Head.subsidiary w 0).1
  rw [a,m,x,u,ha] at q6
  rw [c,n,z,l] at q5
  rw [e,t,h3,u,l,ha] at q3
  dsimp only at k
  rw [bottom7 y,z,x,u,l,ha] at k
  have f : w.f= -4*v := by
    change _= -2*w.f at q6
    linear_combination q6/2
  have g : w.g= -4*w.b*v := by
    change _= -2*w.g at q5
    linear_combination q5/2
  have j : d.L.coeff 3= -4*w.b*v := by
    change _=0-2*d.L.coeff 3 at q3
    linear_combination q3/2
  change 0^2*(-2*w.b)-2*0*w.f+0-(d.L.coeff 3+3*1*w.g+3*w.b*w.f)+
    w.f*(-2*w.b)+w.g*(-2*1)=0 at k
  rw [f,g,j] at k
  have b : w.b*v=0 := by linear_combination k/44
  have h0 := (mul_eq_zero.mp b).resolve_left hb
  rw [h0,mul_zero] at f g j
  exact ⟨f,g,j⟩

#print axioms raw_seven
#print axioms cancel_seven
#print axioms tied_rows
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
