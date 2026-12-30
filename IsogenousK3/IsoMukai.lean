import TridentOrdinary
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

namespace IsoMukai

/-- Coordinates on U ⊥ R and H⁰ ⊕ H⁴ ⊕ (U ⊥ R). -/
abbrev H (K R : Type*) := K × K × R
abbrev M (K R : Type*) := K × K × H K R

section Lattice

variable {K R : Type*} [CommRing K] [AddCommGroup R] [Module K R]
  (B : R →ₗ[K] R →ₗ[K] K)

def pair (x y : H K R) : K := x.1*y.2.1 + x.2.1*y.1 + B x.2.2 y.2.2

def mukai (x y : M K R) : K :=
  pair B x.2.2 y.2.2 - x.1*y.2.1 - x.2.1*y.1

def intersection : LinearMap.BilinForm K (H K R) :=
  LinearMap.mk₂ K (pair B)
    (by intros; simp [pair]; ring)
    (by intros; simp [pair, smul_eq_mul]; ring)
    (by intros; simp [pair]; ring)
    (by intros; simp [pair, smul_eq_mul]; ring)

def form : LinearMap.BilinForm K (M K R) :=
  LinearMap.mk₂ K (mukai B)
    (by intros; simp [mukai, pair]; ring)
    (by intros; simp [mukai, pair, smul_eq_mul]; ring)
    (by intros; simp [mukai, pair]; ring)
    (by intros; simp [mukai, pair, smul_eq_mul]; ring)

def h (s d : K) : H K R := (1, s^2*d, 0)
def t (s d : K) : H K R := (1, -s^2*d, 0)
def h' (d : K) : H K R := (1, d, 0)
def t' (d : K) : H K R := (1, -d, 0)
def divH (s d : K) (x : H K R) : K := x.1*s^2*d+x.2.1

def incl (x : H K R) : M K R := (0, 0, x)
def pt : M K R := (0, 1, 0)
def unitClass : M K R := (1, 0, 0)

theorem pair_h (s d : K) (x : H K R) : pair B x (h s d) = divH s d x := by
  simp [h, pair, divH, mul_assoc]

theorem h_sq (s d : K) : pair B (h s d) (h s d) = 2 * s^2 * d := by
  rw [pair_h]
  simp [divH,h]
  ring

theorem h_perp_t (s d : K) : pair B (t s d) (h s d) = 0 := by
  rw [pair_h]
  simp [divH, t]

def act (s d : K) (x : M K R) : M K R :=
  (-d*s*x.1-s*x.2.1-d*s^2*x.2.2.1-x.2.2.2.1, x.2.2.1,
   x.1+s*x.2.2.1, -x.2.1-d*s*x.2.2.1, x.2.2.2.2)

def back (s d : K) (x : M K R) : M K R :=
  (x.2.2.1-s*x.2.1, -x.2.2.2.1-d*s*x.2.1, x.2.1,
   -d*s*x.2.2.1+s*x.2.2.2.1+d*s^2*x.2.1-x.1, x.2.2.2.2)

def orient (j : Bool) (x : M K R) : M K R :=
  if j then (-x.1, -x.2.1, x.2.2) else x

omit [AddCommGroup R] [Module K R] in
theorem back_act (s d : K) (x : M K R) : back s d (act s d x) = x := by
  simp only [act, back, Prod.ext_iff]
  exact ⟨by ring, by ring, trivial, by ring, trivial⟩

omit [AddCommGroup R] [Module K R] in
theorem act_back (s d : K) (x : M K R) : act s d (back s d x) = x := by
  simp only [act, back, Prod.ext_iff]
  exact ⟨by ring, trivial, by ring, by ring, trivial⟩

omit [AddCommGroup R] [Module K R] in
theorem orient_invol (j : Bool) (x : M K R) : orient j (orient j x) = x := by
  cases j <;> simp [orient]

def g (s d : K) (j : Bool) : M K R ≃ₗ[K] M K R where
  toFun x := act s d (orient j x)
  invFun x := orient j (back s d x)
  left_inv x := by simp only [back_act, orient_invol]
  right_inv x := by simp only [orient_invol, act_back]
  map_add' x y := by
    cases j <;> simp [act,orient,Prod.ext_iff] <;> constructor <;>
      first | ring1 | constructor <;> ring
  map_smul' c x := by
    cases j <;> simp [act,orient,Prod.ext_iff,smul_eq_mul] <;> constructor <;>
      first | ring1 | constructor <;> ring

theorem g_apply (s d : K) (j : Bool) (x : M K R) :
    g s d j x = act s d (orient j x) := rfl

theorem mukai_g (s d : K) (j : Bool) (x y : M K R) :
    mukai B (g s d j x) (g s d j y) = mukai B x y := by
  cases j <;> simp [g_apply, orient, act, mukai, pair] <;> ring

def isometry (s d : K) (j : Bool) : (form B).IsometryEquiv (form B) :=
  { g s d j with map_app' := mukai_g B s d j }

theorem g_incl (s d : K) (j : Bool) (x : H K R) :
    g s d j (incl x) =
    (-divH s d x, x.1, s*x.1, -s*x.1*d, x.2.2) := by
  cases j <;> simp [g_apply, act, orient, incl, divH, Prod.ext_iff] <;>
    constructor <;> ring

/-- Sign of the rank of the point restriction. -/
def sign (K : Type*) [CommRing K] (j : Bool) : K := if j then 1 else -1

theorem g_pt (s d : K) (j : Bool) :
    g s d j (pt : M K R) = (sign K j*s, 0, 0, sign K j, 0) := by
  cases j <;> simp [g_apply, act, orient, pt, sign]

theorem g_h (s d : K) (j : Bool) :
    g s d j (incl (h s d : H K R)) = (-(2*s^2*d), 1, s, -s*d, 0) := by
  rw [g_incl]
  simp [h, divH]
  ring

theorem g_t (s d : K) (j : Bool) :
    g s d j (incl (t s d : H K R)) = (0, 1, s, -s*d, 0) := by
  rw [g_incl]
  simp [t, divH]

end Lattice

section Integral

variable {R : Type*} [AddCommGroup R] [Module ℤ R] (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ)

def row (x z : H ℤ R) : Cross.Row := ⟨x.1, x.2.1, B x.2.2 z.2.2⟩
def star (z : H ℤ R) : Cross.Star := ⟨z.1, z.2.1⟩
def phi (s : ℤ) (x z : H ℤ R) : ℤ := Cross.phi s (row B x z) (star z)

theorem phi_apply (s : ℤ) (x z : H ℤ R) :
    phi B s x z = x.2.1*z.1 + s^2*x.1*z.2.1 + s*B x.2.2 z.2.2 := rfl

theorem low (s d : ℤ) (j : Bool) (x z : H ℤ R) :
    (g s d j (incl x)).1 = Cross.low s d j (row B x z) := by
  rw [g_incl, Cross.low_read]
  rfl

theorem mix (s d : ℤ) (j : Bool) (x z : H ℤ R) :
    pair B (g s d j (incl x)).2.2 z = Cross.mix s d j (row B x z) (star z) := by
  rw [g_incl]
  unfold Cross.mix
  rw [Cross.iso_input]
  rfl

theorem point_eq (s d : ℤ) (j : Bool) :
    Cross.point s d j = ((sign ℤ j * s : ℤ) : ℚ) := by
  unfold Cross.point
  rw [Cross.point_rank]
  cases j <;> simp [sign]

end Integral

end IsoMukai
