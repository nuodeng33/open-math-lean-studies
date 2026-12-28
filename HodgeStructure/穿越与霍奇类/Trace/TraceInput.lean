import TraceRank

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable {K : Type*} [Field K]

/-- There is no unknown corrected projector in these input data. -/
structure Input (N M : Matrix ι ι K) (D q : ℕ) where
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
  E : Matrix ι ι S
  H : Matrix ι ι T
  raw : loc.mapMatrix B = loc (u^D) • A
  start : bd.mapMatrix B = base.mapMatrix N + t • (base.mapMatrix M + t • H)
  U : Type
  [uu : Ring U]
  special : Matrix ι ι S →+* U
  kernel_pow : ∀ x, special x = 0 → x^(q+1) = 0
  central : IsIdempotentElem E
  actual : special A = special E
  rank : R
  rank0 : trace E = loc rank

attribute [instance] Input.rr Input.ss Input.tt Input.torsion Input.uu

namespace Input
open OrderWindow
variable {N M : Matrix ι ι K} {D q : ℕ}

theorem error (J : Input N M D q) : (J.A*(J.A-1))^(q+1) = 0 :=
  (corrected J.special J.kernel_pow J.central J.actual).1

def project (J : Input N M D q) : Data N M D q where
  R := J.R
  S := J.S
  T := J.T
  half := J.half
  loc := J.loc
  inj := J.inj
  bd := J.bd
  base := J.base
  u := J.u
  van := J.van
  t := J.t
  stop := J.stop
  alive := J.alive
  B := J.B
  A := J.A
  P := aeval J.A (hermite q)
  H := J.H
  raw := J.raw
  start := J.start
  defect := J.error
  comm := commutes J.A (hermite q)
  idem := (hermite_jets q).idem J.error
  near := ⟨q+1,(hermite_jets q).near J.error⟩
  rank := J.rank
  regular := (correct_rank J.special J.kernel_pow J.central J.actual
    (commutes J.A (hermite q)) ((hermite_jets q).idem J.error)
      ⟨q+1,(hermite_jets q).near J.error⟩).trans J.rank0

def clears (J : Input N M D q) (b : ℕ) : Prop :=
  ∃ c : J.R, J.loc c = (J.loc J.u)^b *
    trace (J.loc.mapMatrix J.B * aeval J.A (hermite q))

theorem boundary_formula (J : Input N M D (q+1)) (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D) {c : J.R}
    (hc : J.loc c = (J.loc J.u)^((2*(q+1)-1)*D) *
      trace (J.loc.mapMatrix J.B * aeval J.A (hermite (q+1)))) :
    ((q:ℤ)+1) • J.bd c = ((-1:ℤ)^q * (Nat.choose (2*q) q : ℤ)) •
      (J.t^(q+1) * J.base (trace ((V*M*U)^(q+1)))) :=
  J.project.formula U V hN hn hd hc

/-- Through the specialization, explicit Hermite polynomial, actual
product trace and boundary algebra, to the distinct-mode window. -/
theorem bounds [IsAlgClosed K] [CharZero K] (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D)
    (h : ¬ IsNilpotent (V*M*U)) (hq : modes (V*M*U) ≤ q)
    (F : ∀ j, 1 ≤ j → j ≤ q → Input N M D j) :
    ∃ b, IsLeast {b : ℕ | ∀ j (hj : 1 ≤ j) (hj' : j ≤ q), (F j hj hj').clears b} b ∧
      (2*(q-modes (V*M*U))+1)*D ≤ b ∧ b ≤ (2*q-1)*D :=
  joint_bounds U V hN hn hd h hq (fun j hj hj' => (F j hj hj').project)

end Input

end TraceCost
end
