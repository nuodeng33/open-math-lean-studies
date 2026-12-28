import TraceJet

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem map_scale (φ : R →+* S) (c : R) (A : Matrix ι ι R) :
    φ.mapMatrix (c • A) = φ c • φ.mapMatrix A := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem map_trace (φ : R →+* S) (A : Matrix ι ι R) :
    φ (trace A) = trace (φ.mapMatrix A) := by
  simp [Matrix.trace,map_sum]

theorem cleared_poly (φ : R →+* S) (f : ℤ[X]) (z : R)
    {B : Matrix ι ι R} {A : Matrix ι ι S} (hb : φ.mapMatrix B = φ z • A) :
    φ.mapMatrix (numerator f (z • 1) B) = (φ z)^f.natDegree • aeval A f := by
  have hx : φ.mapMatrix B = φ.mapMatrix (z • 1) * A := by
    rw [map_scale,map_one,Matrix.smul_mul,Matrix.one_mul,hb]
  have hc : Commute (φ.mapMatrix (z • (1 : Matrix ι ι R))) A := by
    rw [map_scale,map_one,← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  erw [AffineLift.clear f (φ.mapMatrix (m := ι)) hx hc]
  rw [map_scale,map_one,smul_pow,one_pow,
    Matrix.smul_mul,Matrix.one_mul]
  rfl

/-- This is a scalar in the original ring, prior to inverting the local
equation z. The rank term disappears on the boundary. -/
def num (q : ℕ) (z r : R) (B : Matrix ι ι R) : R :=
  trace (numerator (scalar q) (z • 1) B) + z^(2*q)*r

theorem num_boundary (π : R →+* T) (B : Matrix ι ι R) {q : ℕ} (hq : 0 < q)
    {z : R} (hz : π z = 0) (r : R) :
    π (num q z r B) = (scalar q).leadingCoeff • trace ((π.mapMatrix B)^(2*q)) := by
  have hz' : π.mapMatrix (z • (1 : Matrix ι ι R)) = 0 := by
    rw [map_scale,hz,zero_smul]
  rw [num,map_add,map_mul,map_pow,hz,zero_pow (by omega),zero_mul,add_zero,
    map_trace]
  erw [AffineLift.boundary (scalar q) (π.mapMatrix (m := ι)) hz' B]
  rw [Matrix.trace_smul,scalar_degree hq]

/-- The only trace assumption here is the regularity of the rank of the
projector. No regularity of the product trace or of the projector is used. -/
theorem num_clear (φ : R →+* S) {q : ℕ} (hq : 0 < q) {z r : R}
    {B : Matrix ι ι R} {A P : Matrix ι ι S} (hb : φ.mapMatrix B = φ z • A)
    (ha : (A*(A-1))^(q+1) = 0) (hp : Commute A P) (he : IsIdempotentElem P)
    (hn : IsNilpotent (A-P)) (hr : trace P = φ r) :
    φ (num q z r B) =
      (φ z)^(2*q-1) * (trace (φ.mapMatrix B * P) + trace (φ.mapMatrix B * P)) := by
  rw [num,map_add,map_trace,cleared_poly φ _ z hb,scalar_degree hq]
  erw [scalar_eval ha hp he hn]
  rw [Matrix.trace_smul,smul_eq_mul,sub_mul,add_mul,one_mul,
     Matrix.trace_sub,Matrix.trace_add,hr,map_mul,map_pow,hb,Matrix.smul_mul,
     Matrix.trace_smul,smul_eq_mul,← mul_add (φ z),← mul_assoc,← pow_succ,
     Nat.sub_add_cancel (by omega : 1 ≤ 2*q)]
  ring

end TraceCost
end
