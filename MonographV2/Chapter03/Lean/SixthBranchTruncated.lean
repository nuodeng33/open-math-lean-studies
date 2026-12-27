import SixthBranchSample
import SixthBranchInitial
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! A monic-division certificate may work in the ring with t^(n+1)=0.
For each even row n is its target order. For an odd row n is the target
order plus two. Only the indicated scalar component has to be checked. -/
namespace MF25.ReflectionSixthPacket.Source.Sample
open MultiplicationBudget Lift Lift.Poly Lift.Poly.Weighted RatJet RatJet.Sixth RatJet.Sixth.Solution
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000

section
open Polynomial
variable {A : Type} [CommRing A]

abbrev Cut (A : Type) [CommRing A] (n : ℕ) :=
  A[X] ⧸ Ideal.span ({X^(n+1)} : Set A[X])

def trunc (A : Type) [CommRing A] (n : ℕ) : A[X] →+* Cut A n :=
  Ideal.Quotient.mk _

theorem nil (n : ℕ) : (trunc A n X)^(n+1)=0 := by
  rw [←map_pow,trunc]
  exact Ideal.Quotient.mk_singleton_self _

theorem coeff_eq {n : ℕ} {p q : A[X]} (h : trunc A n p=trunc A n q)
    (j : ℕ) (hj : j≤n) : p.coeff j=q.coeff j := by
  have e : trunc A n (p-q)=0 := by rw [map_sub,h,sub_self]
  have d := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp e
  have a := X_pow_dvd_iff.mp d j (Nat.lt_succ_of_le hj)
  rw [coeff_sub] at a
  exact sub_eq_zero.mp a

theorem compare {n d : ℕ} {p : A[X]} {r : A}
    (h : trunc A (n+d) (X^d*p)=trunc A (n+d) (X^d*(C r*X^n)))
    (j : ℕ) (hj : j≤n) : p.coeff j=if j=n then r else 0 := by
  have e := coeff_eq h (j+d) (Nat.add_le_add_right hj d)
  rw [coeff_X_pow_mul,coeff_X_pow_mul,coeff_C_mul_X_pow] at e
  exact e
end

open MvPolynomial
variable {K : Type} [Field K] [CharZero K]

def cost (i : Fin 11) : ℕ := if i.val=5 ∨ i.val=8 then 0 else 2

def side {R : Type} [CommRing R] {V : R} (i : Fin 11) (x : QuadraticAlgebra R V 0) :=
  if i.val=5 ∨ i.val=8 then x.re else x.im

def residueTest (m : AffineB.Labels K) (f : B K →+* Polynomial (Plane K))
    (i : Fin 11) (n : ℕ) (r : Plane K) :=
  let q := trunc (Plane K) (n+cost i)
  let z := q Polynomial.X
  let v := q (Polynomial.C (X 4))
  let row := localRow m (q.comp f) v (z^2) i
  side i row = z^cost i * (q (Polynomial.C r)*z^n)

theorem factor_read {A R : Type} [CommRing A] [CommRing R] (i : Fin 11)
    {u : A} (v z : R) (φ : A →+* R) (e : φ u=(z^2)^2*v) (x : QuadraticAlgebra A u 0) :
    z^cost i*φ (if i.val=5 ∨ i.val=8 then x.re else x.im)=side i (swap u v (z^2) φ e x) := by
  unfold cost side
  split_ifs
  · rw [pow_zero,one_mul]
    rfl
  · rfl

theorem compare_row {m : AffineB.Labels K} {f : B K →+* Polynomial (Plane K)}
    (e : f (X 4)=Polynomial.X^4*Polynomial.C (X 4)) {i : Fin 11} {n : ℕ} {r : Plane K}
    (h : residueTest m f i n r) (j : ℕ) (hj : j≤n) :
    (f (polynomial m i)).coeff j=if j=n then r else 0 := by
  let q := trunc (Plane K) (n+cost i)
  let z := q Polynomial.X
  let v := q (Polynomial.C (X 4))
  have a : (q.comp f) (X 4)=(z^2)^2*v := by
    rw [RingHom.comp_apply,e,map_mul,map_pow,←pow_mul]
  change side i (localRow m (q.comp f) v (z^2) i) = z^cost i * (q (Polynomial.C r)*z^n) at h
  rw [transport m _ _ _ a] at h
  apply compare (d:=cost i) _ j hj
  change q _=q _
  simp only [map_mul,map_pow]
  change z^cost i*q (f (polynomial m i)) = z^cost i * (q (Polynomial.C r)*z^n)
  rw [←h]
  exact factor_read i v z (q.comp f) a (both m i)

def testMap (w : Column ℕ) : B K →+* Polynomial (Plane K) :=
  eval₂Hom (Polynomial.C.comp (C : K →+* Plane K))
    (fill (raised w (Polynomial.X : Polynomial (Plane K)) (Polynomial.C ∘ (X : Column (Plane K)))) Polynomial.X)

omit [CharZero K] in
theorem test_point (p : B K) (w : Column ℕ) : testMap w p=jet p w 1 := by
  simp only [testMap,Lift.Poly.Weighted.jet,map_one,one_mul]

def shiftMap (a b : K) : B K →+* Polynomial (Plane K) :=
  (testMap secondWeight).comp (eval₂Hom C (fill (shift (C a) (C b) (X ∘ Fin.castSucc) (X 11)) (X 11)))

omit [CharZero K] in
theorem test_square {w : Column ℕ} (h : w 4=4) :
    testMap (K:=K) w (X 4)=Polynomial.X^4*Polynomial.C (X 4) := by
  rw [testMap,eval₂Hom_X']
  change Polynomial.X^w 4*Polynomial.C (X 4)=_
  rw [h]

omit [CharZero K] in
theorem shift_square (a b : K) :
    shiftMap a b (X 4)=Polynomial.X^4*Polynomial.C (X 4) := by
  rw [shiftMap,RingHom.comp_apply,eval₂Hom_X']
  exact test_square (w:=secondWeight) rfl

structure Tests (m : AffineB.Labels K) (b : ℕ → K) : Prop where
  first : ∀ i, residueTest m (testMap firstWeight) i (order i) (initial b (First.table.row i))
  deep : ∀ i, residueTest m (shiftMap (3*m 30/8) (m 30/16)) i (deepOrder i)
    (initial b (Deep.table.row i))

theorem Tests.initial {m : AffineB.Labels K} {b : ℕ → K} (h : Tests m b) :
    InitialJets m b := by
  constructor
  · intro i n hn
    rw [←test_point]
    exact compare_row (test_square (w:=firstWeight) rfl) (h.first i) n hn
  · intro i n hn
    rw [←test_point]
    exact compare_row (shift_square _ _) (h.deep i) n hn

#print axioms nil
#print axioms factor_read
#print axioms compare_row
#print axioms Tests.initial
end
end MF25.ReflectionSixthPacket.Source.Sample
