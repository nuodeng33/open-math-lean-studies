import IsoMukaiPeriod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace IsoMukai

open Matrix

section Projection

variable {K R : Type*} [Field K] [AddCommGroup R] [Module K R]
  (B : R →ₗ[K] R →ₗ[K] K)

/-- The real part of exp(iω) when ω² = 2c. -/
def realExp (c : K) : M K R := (1,-c,0)

def gram2 (x y u v : M K R) : Matrix (Fin 2) (Fin 2) K :=
  !![mukai B x u, mukai B x v; mukai B y u, mukai B y v]

def projectedPlane (s d : K) (j : Bool) : Matrix (Fin 2) (Fin 2) K :=
  gram2 B (g s d j (realExp (s^2*d))) (g s d j (incl (h s d)))
    (twist s⁻¹ (realExp d)) (twist s⁻¹ (incl (h' d)))

theorem projected_det {s : K} (hs : s ≠ 0) (d : K) (j : Bool) :
    (projectedPlane B s d j).det =
      -sign K j * (2*d*(1+s^2*d*(s^2*d+d))) := by
  rw [projectedPlane, gram2, det_fin_two_of, g_h]
  cases j <;> simp [realExp, g_apply, act, orient, mukai, twist, incl, h', pair, sign] <;>
    field_simp <;> ring

/-- Cross-Gram matrix of the image under g of the four ordered positive
directions Re σ, Im σ, Re exp(ih), Im exp(ih) against their target
counterparts in the B-twisted marking. -/
def projectedFour (s d : K) (j : Bool) (p q : H K R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  let p₁ := g s d j (incl p)
  let q₁ := g s d j (incl q)
  let u₁ : M K R := g s d j (realExp (s^2*d))
  let v₁ : M K R := g s d j (incl (h s d))
  let p₂ := twist s⁻¹ (incl (iota s d p))
  let q₂ := twist s⁻¹ (incl (iota s d q))
  let u₂ : M K R := twist s⁻¹ (realExp d)
  let v₂ : M K R := twist s⁻¹ (incl (h' d))
  fromBlocks (gram2 B p₁ q₁ p₂ q₂) (gram2 B p₁ q₁ u₂ v₂)
    (gram2 B u₁ v₁ p₂ q₂) (gram2 B u₁ v₁ u₂ v₂)

theorem projected_four_det {s d : K} (hs : s ≠ 0) (j : Bool)
    {p q : H K R} (hp : pair B p (h s d) = 0) (hq : pair B q (h s d) = 0) :
    (projectedFour B s d j p q).det =
      (pair B p p * pair B q q - pair B p q * pair B q p) *
      (-sign K j * (2*d*(1+s^2*d*(s^2*d+d)))) := by
  have hp' := g_primitive B hs j p hp
  have hq' := g_primitive B hs j q hq
  have e : gram2 B (g s d j (incl p)) (g s d j (incl q))
      (twist s⁻¹ (realExp d)) (twist s⁻¹ (incl (h' d))) = 0 := by
    rw [hp', hq']
    simp only [gram2, mukai_twist]
    have a (x : H K R) : mukai B (incl x) (realExp d) = 0 := by
      simp [mukai, incl, realExp, pair]
    have b (x : H K R) : mukai B (incl (iota s d x)) (incl (h' d)) = 0 := by
      simp [mukai, incl, iota_orthogonal]
    simp only [a,b]
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  unfold projectedFour
  dsimp only
  rw [e, det_fromBlocks_zero₁₂, ← hp', ← hq']
  change _ * (projectedPlane B s d j).det = _
  rw [projected_det B hs, gram2, det_fin_two_of]
  simp only [mukai_g]
  simp [mukai, incl]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem signed_g {s d : K} (hs : s ≠ 0) (hd : 0 < d)
    {p q : H K R} (hp : pair B p (h s d) = 0) (hq : pair B q (h s d) = 0)
    (pos : 0 < pair B p p * pair B q q - pair B p q * pair B q p) :
    0 < (projectedFour B s d false p q).det ∧ (projectedFour B s d true p q).det < 0 := by
  have h : 0 < 2*d*(1+s^2*d*(s^2*d+d)) := by positivity
  rw [projected_four_det B hs false hp hq, projected_four_det B hs true hp hq]
  simp [sign, mul_pos pos h]

end Projection

end IsoMukai
