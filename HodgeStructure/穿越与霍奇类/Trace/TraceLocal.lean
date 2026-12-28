import TraceDetect

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable {K : Type*} [Field K]

/-- Local data at a boundary point. The regular ring maps into the
localization, and separately to a ring of boundary jets. The higher
coefficients differ freely at the different orders. -/
structure Data (N M : Matrix ι ι K) (D q : ℕ) where
  R : Type
  S : Type
  T : Type
  [rr : CommRing R]
  [ss : CommRing S]
  [tt : CommRing T]
  [torsion : Module.IsTorsionFree ℤ T]
  half : ∃ c : R, c+c=1
  loc : R →+* S
  inj : Function.Injective loc
  bd : R →+* T
  base : K →+* T
  u : R
  van : bd u = 0
  t : T
  stop : t^(q+1) = 0
  alive : t^q ≠ 0
  B : Matrix ι ι R
  A : Matrix ι ι S
  P : Matrix ι ι S
  H : Matrix ι ι T
  raw : loc.mapMatrix B = loc (u^D) • A
  start : bd.mapMatrix B = base.mapMatrix N + t • (base.mapMatrix M + t • H)
  defect : (A*(A-1))^(q+1) = 0
  comm : Commute A P
  idem : IsIdempotentElem P
  near : IsNilpotent (A-P)
  rank : R
  regular : trace P = loc rank

attribute [instance] Data.rr Data.ss Data.tt Data.torsion

namespace Data

variable {N M : Matrix ι ι K} {D q b : ℕ}

def fee (J : Data N M D q) (b : ℕ) : Prop :=
  Clears J.loc J.u (trace (J.loc.mapMatrix J.B * J.P)) b

theorem numerator (J : Data N M D q) (hq : 0 < q) :
    J.loc (num q (J.u^D) J.rank J.B) =
      (J.loc J.u)^((2*q-1)*D) *
      (trace (J.loc.mapMatrix J.B * J.P) + trace (J.loc.mapMatrix J.B * J.P)) := by
  have h := num_clear J.loc hq J.raw J.defect J.comm J.idem J.near J.regular
  rw [map_pow,← pow_mul,Nat.mul_comm D] at h
  exact h

theorem upper (J : Data N M D q) (hq : 0 < q) : J.fee ((2*q-1)*D) :=
  clears_half J.half ⟨_,J.numerator hq⟩

theorem lower [CharZero K] (J : Data N M D q) (hq : 0 < q) (hd : 0 < D)
    (hn : N*N = 0) (hs : trace ((N*M)^q) ≠ 0) (h : J.fee b) :
    (2*q-1)*D ≤ b := by
  have hu : J.bd (J.u^D) = 0 := by rw [map_pow,J.van,zero_pow hd.ne']
  have hh := numerator_ne hq J.rank J.bd J.base hu hn J.stop J.alive J.start hs
  by_contra! hl
  exact cannot_decrease J.loc J.inj J.bd J.van hh (J.numerator hq) hl (clears_double h)

theorem least [CharZero K] (J : Data N M D q) (hq : 0 < q) (hd : 0 < D)
    (hn : N*N = 0) (hs : trace ((N*M)^q) ≠ 0) :
    IsLeast {b | J.fee b} ((2*q-1)*D) :=
  ⟨J.upper hq,fun _ h => J.lower hq hd hn hs h⟩

end Data

end TraceCost
end
