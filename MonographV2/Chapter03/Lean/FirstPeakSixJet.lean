import SecondActualDualRows
import SixthBranchParity
import FirstPeakReduction

/-! Two opposite roots specialize to a square-zero solution over the original residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R S : Type} [CommRing R] [CommRing S]

def jet (φ : R →+* S) : R[X] →+* DualNumber S :=
  twoSlots.comp (Polynomial.mapRingHom φ)

theorem jet_const (φ : R →+* S) (r : R) :
    jet φ (C r)=algebraMap S (DualNumber S) (φ r) := by
  change twoSlots (Polynomial.map φ (C r))=_
  rw [Polynomial.map_C]
  ext
  · exact coeff_C_zero
  change (C (φ r)).coeff 1=0
  rw [coeff_C,ite_eq_right (by decide)]

theorem jet_X (φ : R →+* S) :
    jet φ X=(DualNumber.eps : DualNumber S) := by
  change twoSlots (Polynomial.map φ X)=_
  rw [Polynomial.map_X]
  ext
  · change (X:S[X]).coeff 0=0
    rw [coeff_X,ite_eq_right (by decide)]
  change (X:S[X]).coeff 1=1
  exact coeff_X_one

theorem opposite [IsDomain R] [CharZero R] (φ : R →+* S)
    (p : R[X]) (z : R) (hn : z≠0) (hz : φ z=0)
    (a : p.eval z=0) (b : p.eval (-z)=0) : jet φ p=0 := by
  obtain ⟨f,hf⟩ := (dvd_iff_isRoot (a:=z) (p:=p)).mpr a
  rw [hf,eval_mul,eval_sub,eval_X,eval_C] at b
  have e : -z-z≠0 := by
    rw [show -z-z= -2*z by ring]
    exact mul_ne_zero (by norm_num) hn
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot (a:= -z) (p:=f)).mpr ((mul_eq_zero.mp b).resolve_left e)
  rw [hf,hg,map_mul,map_mul,map_sub,map_sub,jet_const,jet_const,map_neg,hz,neg_zero,map_zero,
    sub_zero,jet_X,←mul_assoc,DualNumber.eps_mul_eps,zero_mul]

#print axioms jet_const
#print axioms jet_X
#print axioms opposite
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
