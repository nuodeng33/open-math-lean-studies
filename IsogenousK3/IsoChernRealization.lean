import IsoChernTwist
import IsoChernPicard

/-! A twisted character on the ring of tensor powers of a fixed twist.
The comparison with the ordinary character is stated degree by degree
for every ordinary class. Only the original kernel, never the untwisted
products, is identified with Fourier–Mukai data. -/

noncomputable section
namespace IsoChern.Space.Twist
open IsoMukai

variable {I R K B T : Type*} [CommRing K] [CommRing B] [Algebra ℚ B] [CommRing T]
  {S : Space K B} {W : S.Twist T}

structure Realization (W : S.Twist T) (e : S.Eval) where
  beta : T →+* Triple
  a : ∀ u, beta (W.a u) = Triple.clearX (beta u)
  b : ∀ u, beta (W.b u) = Triple.clearY (beta u)
  dual : ∀ u, beta (W.dual u) = Triple.dual (beta u)
  rank : ∀ u, Triple.rk (beta u) = (W.rank u : ℚ)
  compare : ∀ n u, e.ev (S.ch n u) = Triple.grade n (beta (W.inc u))

namespace Realization

variable {e : S.Eval} (f : W.Realization e)

theorem jet13 (u : K) : e.jet13 u = Triple.jet13 (f.beta (W.inc u)) := by
  rw [Eval.jet13, f.compare, f.compare, f.compare]
  rfl

theorem jet23 (u : K) : e.jet23 u = Triple.jet23 (f.beta (W.inc u)) := by
  rw [Eval.jet23, f.compare, f.compare, f.compare]
  rfl

theorem picard {e : I → S.Eval} (t : ∀ i, W.Realization (e i)) (h : DetectDivisors e) :
    S.Picard :=
  picard_of_detection e h fun i u => ⟨_, (t i).compare 1 u⟩

end Realization

namespace Copies
variable (C : W.Copies)

theorem jet13_F {e : S.Eval} (f : W.Realization e) :
    e.jet13 C.F =
      (Triple.jet13 (f.beta C.L)).mul (Triple.jet13 (f.beta C.L)).restrict.dual := by
  rw [f.jet13, C.incF, map_mul, f.dual, A, f.a, Triple.jet13_mul,
    Triple.jet13_dual, Triple.jet13_clear]

theorem jet23_G {e : S.Eval} (f : W.Realization e) :
    e.jet23 C.G =
      (Triple.jet23 (f.beta C.R)).mul (Triple.jet23 (f.beta C.R)).restrict.dual := by
  rw [f.jet23, C.incG, map_mul, f.dual, A, C.agree, f.b, Triple.jet23_mul,
    Triple.jet23_dual, Triple.jet23_clear]

variable [AddCommGroup R] [Module ℤ R]
  {e : Index R → S.Eval} {t : ∀ i, W.Realization (e i)}
  {b : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {P : Kernel R} {s d : ℤ} {j : Bool}

/-- Identification with the two pullbacks of a single kernel, tested
against H² vectors and the point class. -/
structure Pullback (C : W.Copies) (t : ∀ i : Index R, W.Realization (e i))
    (P : Kernel R) : Prop where
  left : ∀ i, Triple.jet13 ((t i).beta C.L) = IsoMukai.ch P i.1 i.2.2
  right : ∀ i, Triple.jet23 ((t i).beta C.R) = IsoMukai.ch P i.2.1 i.2.2

omit [Module ℤ R] in
theorem rank (p : C.Pullback t P) : (W.rank C.L : ℚ) = P pt pt := by
  let i : Index R := (0,0,0)
  rw [← (t i).rank]
  exact congrArg Jet.rank (p.left i)

theorem factors (h : Induces b s d j P) (p : C.Pullback t P) :
    C.pair.Factors s d j (series b) (fun i => qB P i.2.2) e := by
  apply C.pair.factors h (C.rank p)
  · intro i
    change (e i).jet13 C.F = _
    rw [C.jet13_F (t i), p.left i, restrict_ch]
    rfl
  · intro i
    change (e i).jet23 C.G = _
    rw [C.jet23_G (t i), p.right i, restrict_ch]
    rfl

theorem result (hs : s ≠ 0) (detect : DetectDivisors e)
    (h : Induces b s d j P) (p : C.Pullback t P) :
    (∀ n < 3, S.ch n C.pair.x = 0) ∧
    reg e (S.ch 3 C.pair.x) = Cross.values s d (series b) := by
  have pic := Realization.picard t detect
  have f := C.factors h p
  exact ⟨C.pair.low pic (f.nonzero hs), C.pair.values pic hs f⟩

end Copies
end IsoChern.Space.Twist
