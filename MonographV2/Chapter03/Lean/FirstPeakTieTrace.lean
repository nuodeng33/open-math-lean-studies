import FirstPeakTieAffine
import FirstPeakTieTargets
import FirstPeakScalar

/-! A common lift of the unshifted projection and its reciprocal first derivative. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Tie
variable {K : Type} [Field K]

structure Trace (A : ValuationSubring K) (d : Division K) (b : Division (ResidueField A)) : Prop where
  v : ∀ i, reads A (d.V.coeff i) (b.V.coeff i)
  w : ∀ i, reads A (d.W.coeff i) (b.W.coeff i)
  l : ∀ i, reads A (d.L.coeff i) (b.L.coeff i)
  p : ∀ i, reads A ((pOf d.Y d.T).coeff i) ((pOf b.Y b.T).coeff i)
  f : reads A d.F b.F
  g : reads A d.G b.G
  h : reads A d.H b.H
  r : ∀ i, reads A (d.projected i) (b.projected i)
  z : ∀ i, reads A (first d i) (first b i)

variable {A : ValuationSubring K}
theorem transported (d : Division A) (hy : Centered d.Y 32) (ht : Centered d.T 12) :
    Trace A (d.transport A.subtype) (d.transport (residue A)) := by
  let U := wbar d.V d.W
  have hv : Centered d.V 8 := v_top hy ht
  have hp {S : Type} [CommRing S] (φ : A →+* S) :
      pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  have hh {S : Type} [CommRing S] (φ : A →+* S) :
      (d.transport φ).H=φ d.H := (actual_h_map φ hy ht).symm
  have abs_map {E : Type} [Field E] (φ : A →+* E) (i : ℕ) :
      first (d.transport φ) i=((shiftR1 (d.Y/ₘd.T) d.V U).map φ).coeff i := by
    have u : wbar (d.V.map φ) (d.W.map φ)=U.map φ := by simp [U,wbar,coeff_map]
    have q : (d.transport φ).Y/ₘ(d.transport φ).T=(d.Y/ₘd.T).map φ :=
      (map_divByMonic _ ht.monic).symm
    rw [first,Division.v φ ht,Division.w φ hy ht,u,q,(Division.shift_map φ hv _ U).2.1]
  constructor
  · rw [Division.v _ ht,Division.v _ ht]
    exact read_polynomial _
  · rw [Division.w _ hy ht,Division.w _ hy ht]
    exact read_polynomial _
  · rw [Division.l' _ hy ht,Division.l' _ hy ht]
    exact read_polynomial _
  · rw [hp,hp]
    exact read_polynomial _
  · exact read_scalar _
  · exact read_scalar _
  · rw [hh,hh]
    exact read_scalar _
  · intro i
    rw [Division.projection _ hy ht,Division.projection _ hy ht]
    exact read_scalar _
  intro i
  rw [abs_map,abs_map]
  exact read_polynomial _ _

theorem Trace.j {d : Division K} {b : Division (ResidueField A)} (t : Trace A d b) :
    reads A d.J b.J :=
  ((t.l 3).sub ((t.w 2).mul t.g)).sub ((t.w 1).mul t.f)

theorem Trace.ninth {d : Division K} {b : Division (ResidueField A)} (t : Trace A d b) :
    reads A d.ninth b.ninth :=
  (t.r 9).sub ((t.v 6).mul (t.r 11))

theorem Trace.seventh {d : Division K} {b : Division (ResidueField A)} (t : Trace A d b) :
    reads A d.seventh b.seventh :=
  (((t.r 7).sub ((t.v 6).mul t.ninth)).sub ((t.v 5).mul (t.r 10))).sub ((t.v 4).mul (t.r 11))

#print axioms transported
#print axioms Trace.j
#print axioms Trace.ninth
#print axioms Trace.seventh
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
