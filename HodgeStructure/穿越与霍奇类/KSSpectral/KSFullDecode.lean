import KSFullRational

namespace KSFull
open Finset

/-- The measured four-form and the invariant two-form suffice. Division
is exact in every coordinate. -/
def observation (a b c d : C) : ℤ :=
  (-(lift4 transformed a b c d) - 1536*square chi a b c d) / 5632

theorem measuredOmega : observation = lift4 omega := by
  funext a b c d
  have h := rawPacket.2.2.1 (letter a) (letter b) (letter c) (letter d)
  have k : square chi a b c d =
    square (qform h3) (letter a) (letter b) (letter c) (letter d) := by
    change square (mat chiS) a b c d = _
    rw [← lastEq]
    rfl
  rw [observation,k]
  unfold lift4 transformed
  omega


def observedQ (a b c d : C) : ℚ := observation a b c d

theorem actualOmega : observedQ = actual.omega := by
  funext a b c d
  rw [observedQ,measuredOmega,axesOmega,KSClifford.System.omega]
  simp only [Int.cast_sum,Int.cast_mul,actualInv,actualP,square,KSClifford.sq4,
     Int.cast_add,Int.cast_sub,rational_apply]

/-- Built only out of the two-form, its inverse and the observed
quartic coordinates, with no input fixing the Clifford axes. -/
def decoded : Module.End ℚ QMat :=
   KSClifford.decoder 9 observedQ (rational chi) (rational dual)

theorem decode : decoded = qProject := by
  ext A : 1
  rw [decoded,actualOmega]
  change KSClifford.decoder (Fintype.card Axis) actual.omega actual.χ actual.dual A = _
  rw [actual.projection (by decide),KSClifford.System.signal_apply,qprojApply,
      smul_sum,Fintype.card_fin]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,actualInv]
  change (((32:ℕ):ℚ)⁻¹ * ((eps i:ℚ) * (eqAxis i * A).trace)) • eqAxis i =
     ((eps i:ℚ) * pairing (eqAxis i) A) • eqAxis i
  congr 1
  unfold pairing
  ring

theorem decodePlane (A : QMat) :
    decoded A = ∑ i, ((eps i:ℚ) * pairing (eqAxis i) A) • eqAxis i :=
  by rw [decode,qprojApply]

theorem decodeId (A : QMat) : decoded (decoded A) = decoded A := by
  rw [decode,qprojId]

theorem actualSlope : KSSpectrum.slope ℚ 32 9 = 46 := by
  norm_num [KSSpectrum.slope]

theorem actualRoots : KSSpectrum.roots ℚ 9 = [18,14,10,6,2,-2,-6,-10,-14,-18] :=
  by decide +kernel

end KSFull
