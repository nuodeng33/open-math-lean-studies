module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.Tactic

/-!
# Chord concurrence for odd regular polygons

Squaring moves a primitive root to a Galois conjugate for odd order.
Apply this to a determinant with integer coefficients, before using the
coordinates of the given intersection. This avoids an algebraicity
hypothesis on the intersection point. Lines below are real affine lines in ℂ.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace RankCompetition.NR01.Odd

variable {n : ℕ}

/-- An integer polynomial relation on a primitive root survives every
cyclotomic conjugation. -/
theorem primitive_relation_pow {ζ : ℂ} {k : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (hk : Nat.Coprime k n)
    (P : ℤ[X]) (hP : aeval ζ P = 0) : aeval (ζ ^ k) P = 0 := by
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hP
  rw [hQ, hζ.minpoly_eq_pow_coprime hk, map_mul, minpoly.aeval, zero_mul]

/-- The signed area determinant of the three (product, sum) pairs. -/
def chordDet {R : Type*} [CommRing R] (u v s t a b : R) : R :=
  (s + t - (u + v)) * (a * b - u * v) -
    (a + b - (u + v)) * (s * t - u * v)

/-- All six roots are powers of one generator. Conjugate the determinant
relation, with no restrictions on the orders of those six individual roots. -/
theorem chordDet_pow {k : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n)
    {u v s t a b : ℂ}
    (hu : u ^ n = 1) (hv : v ^ n = 1) (hs : s ^ n = 1)
    (ht : t ^ n = 1) (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h : chordDet u v s t a b = 0) :
    chordDet (u ^ k) (v ^ k) (s ^ k) (t ^ k) (a ^ k) (b ^ k) = 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hv
  obtain ⟨l, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hs
  obtain ⟨m, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  obtain ⟨p, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
  obtain ⟨q, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hb
  have hp := primitive_relation_pow hn hζ hk
    (chordDet (X ^ i) (X ^ j) (X ^ l) (X ^ m) (X ^ p) (X ^ q))
    (by simpa only [chordDet, map_mul, map_add, map_sub, map_pow, aeval_X] using h)
  simp only [chordDet, map_mul, map_add, map_sub, map_pow, aeval_X] at hp
  simpa only [chordDet, ← pow_mul, Nat.mul_comm k] using hp

private theorem chordDet_of_affine {u v s t a b A B : ℂ}
    (h₁ : u + v = A + B * (u * v)) (h₂ : s + t = A + B * (s * t))
    (h₃ : a + b = A + B * (a * b)) : chordDet u v s t a b = 0 := by
  unfold chordDet
  rw [h₁, h₂, h₃]
  ring

private theorem chordDet_sq {u v s t a b A B : ℂ}
    (h₁ : u + v = A + B * (u * v)) (h₂ : s + t = A + B * (s * t))
    (h₃ : a + b = A + B * (a * b)) :
    chordDet (u^2) (v^2) (s^2) (t^2) (a^2) (b^2) =
      2 * (A * B - 1) * (s*t - u*v) * (a*b - u*v) * (a*b - s*t) := by
  have aux (x y : ℂ) : x^2 + y^2 = (x+y)^2 - 2 * (x*y) := by ring
  unfold chordDet
  rw [aux u v, aux s t, aux a b, h₁, h₂, h₃, ← mul_pow, ← mul_pow, ← mul_pow]
  ring

/-- The affine coefficient identity behind the concurrence obstruction. -/
theorem product_eq_one (hn : Odd n) {u v s t a b A B : ℂ}
    (hu : u ^ n = 1) (hv : v ^ n = 1) (hs : s ^ n = 1)
    (ht : t ^ n = 1) (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h₁ : u + v = A + B * (u * v)) (h₂ : s + t = A + B * (s * t))
    (h₃ : a + b = A + B * (a * b))
    (h₂₁ : s * t ≠ u * v) (h₃₁ : a * b ≠ u * v) (h₃₂ : a * b ≠ s * t) :
    A * B = 1 := by
  have h := chordDet_pow hn.pos (Nat.coprime_two_left.mpr hn)
    hu hv hs ht ha hb (chordDet_of_affine h₁ h₂ h₃)
  rw [chordDet_sq h₁ h₂ h₃] at h
  have hp := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h₃₂)
  have hq := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr h₃₁)
  have hr := (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr h₂₁)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left two_ne_zero)

/-- A chord is specified by two distinct vertices, without imposing an
orientation or an order on the vertices around the circle. -/
structure Chord (n : ℕ) where
  u : ℂ
  v : ℂ
  hu : u ^ n = 1
  hv : v ^ n = 1
  ne : u ≠ v

namespace Chord

def carrier (C : Chord n) : AffineSubspace ℝ ℂ := line[ℝ, C.u, C.v]

def IsEndpoint (C : Chord n) (z : ℂ) : Prop := z = C.u ∨ z = C.v

private theorem mul_conj_root (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) :
    u * conj u = 1 := by
  rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hu hn.ne']
  simp

/-- This is valid on the whole line, including the exterior of the disk. -/
theorem equation (hn : 0 < n) {C : Chord n} {z : ℂ} (hz : z ∈ C.carrier) :
    C.u + C.v = z + conj z * (C.u * C.v) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
  simp only [map_add, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.ofReal_sub,
    Complex.ofReal_one]
  linear_combination
    ((t : ℂ) - 1) * C.v * (mul_conj_root hn C.hu) -
    (t : ℂ) * C.u * (mul_conj_root hn C.hv)

private theorem endpoint_of_equation {C : Chord n} {z : ℂ}
    (hz : z * conj z = 1) (h : C.u + C.v = z + conj z * (C.u * C.v)) :
    C.IsEndpoint z := by
  have e : (z - C.u) * (z - C.v) = 0 := by
    linear_combination -z * h - C.u * C.v * hz
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

/-- No third vertex lies on one chord line. -/
theorem endpoint_of_root (hn : 0 < n) {C : Chord n} {z : ℂ}
    (hz : z ^ n = 1) (h : z ∈ C.carrier) : C.IsEndpoint z :=
  endpoint_of_equation (mul_conj_root hn hz) (equation hn h)

theorem carrier_ne_of_separated (hn : 0 < n) {C D : Chord n}
    (h : ∀ z, C.IsEndpoint z → ¬D.IsEndpoint z) : C.carrier ≠ D.carrier := by
  intro e
  apply h C.u (Or.inl rfl)
  apply endpoint_of_root hn C.hu
  rw [← e]
  exact left_mem_affineSpan_pair ℝ C.u C.v

theorem key_ne (hn : 0 < n) {C D : Chord n} {z : ℂ}
    (hc : z ∈ C.carrier) (hd : z ∈ D.carrier) (hne : C.carrier ≠ D.carrier) :
    C.u * C.v ≠ D.u * D.v := by
  intro h
  have e : C.u + C.v = D.u + D.v := by rw [equation hn hc, equation hn hd, h]
  have eq : (C.u - D.u) * (C.u - D.v) = 0 := by
    linear_combination C.u * e - h
  apply hne
  unfold carrier
  rcases mul_eq_zero.mp eq with h₁ | h₁
  · have huv := sub_eq_zero.mp h₁
    rw [huv] at e
    rw [huv, add_left_cancel e]
  · have huv := sub_eq_zero.mp h₁
    rw [huv, add_comm D.u D.v] at e
    rw [huv, add_left_cancel e, Set.pair_comm]

/-- Three distinct chord lines through a finite point on an odd regular
polygon must have that point as a common endpoint. -/
theorem concurrent (hn : Odd n) {C D E : Chord n} {z : ℂ}
    (hc : z ∈ C.carrier) (hd : z ∈ D.carrier) (he : z ∈ E.carrier)
    (hcd : C.carrier ≠ D.carrier) (hce : C.carrier ≠ E.carrier)
    (hde : D.carrier ≠ E.carrier) :
    C.IsEndpoint z ∧ D.IsEndpoint z ∧ E.IsEndpoint z := by
  have ec := equation hn.pos hc
  have ed := equation hn.pos hd
  have ee := equation hn.pos he
  have hz := product_eq_one hn C.hu C.hv D.hu D.hv E.hu E.hv ec ed ee
    (key_ne hn.pos hd hc hcd.symm) (key_ne hn.pos he hc hce.symm)
    (key_ne hn.pos he hd hde.symm)
  exact ⟨endpoint_of_equation hz ec, endpoint_of_equation hz ed, endpoint_of_equation hz ee⟩

/-- The six distinct endpoints formulation used for the transverse edges. -/
theorem not_concurrent (hn : Odd n) {C D E : Chord n}
    (hcd : ∀ z, C.IsEndpoint z → ¬D.IsEndpoint z)
    (hce : ∀ z, C.IsEndpoint z → ¬E.IsEndpoint z)
    (hde : ∀ z, D.IsEndpoint z → ¬E.IsEndpoint z) :
    ¬∃ z, z ∈ C.carrier ∧ z ∈ D.carrier ∧ z ∈ E.carrier := by
  rintro ⟨z, hc, hd, he⟩
  obtain ⟨pc, pd, _⟩ := concurrent hn hc hd he
    (carrier_ne_of_separated hn.pos hcd) (carrier_ne_of_separated hn.pos hce)
    (carrier_ne_of_separated hn.pos hde)
  exact hcd z pc pd

end Chord

end RankCompetition.NR01.Odd
