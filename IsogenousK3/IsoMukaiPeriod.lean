import IsoMukaiKernel
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod

namespace IsoMukai

open Submodule

section Rank

attribute [local instance 2000] Prod.instModule

variable {R : Type*} [AddCommGroup R] [Module ℤ R] [Module.Free ℤ R] [Module.Finite ℤ R]

private theorem rank_aux {K S : Type*} [CommRing K] [StrongRankCondition K]
    [AddCommGroup S] [Module K S] [Module.Free K S] [Module.Finite K S]
    (hr : Module.finrank K S = 20) :
    Module.finrank K (H K S) = 22 ∧ Module.finrank K (M K S) = 24 := by
  simp [M, H, hr]

theorem rank24 (hR : Module.finrank ℤ R = 20) :
    Module.finrank ℤ (H ℤ R) = 22 ∧ Module.finrank ℤ (M ℤ R) = 24 := by
  exact rank_aux hR

end Rank

section Change

variable {K R S : Type*} [CommRing K] [AddCommGroup R] [AddCommGroup S] [Module K S]

def extend (ι : R → S) (x : M ℤ R) : M K S :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, ι x.2.2.2.2)

theorem extend_g (ι : R → S) (s d : ℤ) (j : Bool) (x : M ℤ R) :
    extend ι (g s d j x) = g (s : K) (d : K) j (extend ι x) := by
  cases j <;> simp [g_apply, extend, act, orient]

end Change

section Period

variable {K R : Type*} [Field K] [AddCommGroup R] [Module K R]
  (B : R →ₗ[K] R →ₗ[K] K)

/-- e^(b f') = 1 + b f' since f' has square zero. -/
def expF (b : K) : M K R := (1,0,0,b,0)

def twist (b : K) (x : M K R) : M K R :=
  (x.1, x.2.1+b*x.2.2.1, x.2.2.1, x.2.2.2.1+x.1*b, x.2.2.2.2)

theorem cup_expF (b : K) (x : M K R) : cup B x (expF b) = twist b x := by
  simp [cup, expF, twist, pair, mul_comm, add_comm, Prod.ext_iff]

omit [AddCommGroup R] [Module K R] in
theorem twist_add (b c : K) (x : M K R) : twist b (twist c x) = twist (b+c) x := by
  simp [twist]
  constructor <;> ring

def twistEquiv (b : K) : M K R ≃ₗ[K] M K R where
  toFun := twist b
  invFun := twist (-b)
  left_inv x := by simp [twist_add, show ∀ u : M K R, twist 0 u = u by simp [twist]]
  right_inv x := by simp [twist_add, show ∀ u : M K R, twist 0 u = u by simp [twist]]
  map_add' x y := by simp [twist]; constructor <;> ring
  map_smul' c x := by simp [twist, smul_eq_mul]; constructor <;> ring

theorem mukai_twist (b : K) (x y : M K R) :
    mukai B (twist b x) (twist b y) = mukai B x y := by
  simp only [mukai, pair, twist]
  ring

def twistIsometry (b : K) : (form B).IsometryEquiv (form B) :=
  { twistEquiv b with map_app' := mukai_twist B b }

/-- This linear map sends a t + ρ to a s t' + ρ. Only its restriction to
the primitive part is isometric. -/
def iota (s d : K) : H K R →ₗ[K] H K R where
  toFun x := (s*x.1, -s*x.1*d, x.2.2)
  map_add' x y := by simp; constructor <;> ring
  map_smul' c x := by simp [smul_eq_mul]; constructor <;> ring

theorem iota_t (s d : K) : iota s d (t s d : H K R) = s • t' d := by
  simp [iota,t,t',smul_eq_mul]

theorem iota_orthogonal (s d : K) (x : H K R) : pair B (iota s d x) (h' d) = 0 := by
  simp [pair, iota, h']

theorem pair_iota {s d : K} {x y : H K R}
    (hx : pair B x (h s d) = 0) (hy : pair B y (h s d) = 0) :
    pair B (iota s d x) (iota s d y) = pair B x y := by
  rw [pair_h, divH] at hx hy
  have hx' : x.2.1 = -(x.1*s^2*d) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)
  have hy' : y.2.1 = -(y.1*s^2*d) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hy)
  simp only [pair, iota, LinearMap.coe_mk, AddHom.coe_mk, hx', hy']
  ring

theorem g_primitive {s d : K} (hs : s ≠ 0) (j : Bool) (x : H K R)
    (hx : pair B x (h s d) = 0) :
    g s d j (incl x) = twist s⁻¹ (incl (iota s d x)) := by
  rw [pair_h] at hx
  rw [g_incl]
  simp [twist, incl, iota, hx, hs]

theorem g_period {s d : K} (hs : s ≠ 0) (j : Bool)
    {σ τ : H K R} (hσ : pair B σ (h s d) = 0) {a : K} (ha : iota s d σ = a • τ) :
    g s d j (incl σ) = a • twist s⁻¹ (incl τ) := by
  rw [g_primitive B hs j σ hσ, ha]
  simp [twist, incl, smul_eq_mul, mul_left_comm, Prod.ext_iff]

theorem g_period_line {s d : K} (hs : s ≠ 0) (j : Bool)
    {σ τ : H K R} (hσ : pair B σ (h s d) = 0) {a : K} (ha : iota s d σ = a • τ)
    (hne : a ≠ 0) :
    (K ∙ incl σ).map (g s d j).toLinearMap = K ∙ twist s⁻¹ (incl τ) := by
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    g_period B hs j hσ ha, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hne)]

theorem g_period_perp {s d : K} (hs : s ≠ 0) (j : Bool)
    {σ τ : H K R} (hσ : pair B σ (h s d) = 0) {a : K} (ha : iota s d σ = a • τ)
    (hne : a ≠ 0) (x : M K R) :
    mukai B (g s d j x) (twist s⁻¹ (incl τ)) = 0 ↔ mukai B x (incl σ) = 0 := by
  have e := mukai_g B s d j x (incl σ)
  rw [g_period B hs j hσ ha] at e
  change form B (g s d j x) (a • twist s⁻¹ (incl τ)) = form B x (incl σ) at e
  rw [map_smul, smul_eq_mul] at e
  change form B _ _ = 0 ↔ form B _ _ = 0
  rw [← e, mul_eq_zero, or_iff_right hne]

end Period

end IsoMukai
