module

public import RankCompetition.TR05.BandExtension
public import RankCompetition.TR05.GroupDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Projection of mixed tangent columns. Inside a row the weights include
the two scalar corrections from the moving row coordinate. Outside it
only the value and directional derivative are present.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {H R J : Type} {E : Chart H R} {C : Chart K Q}

structure Split (E : Chart H R) (C : Chart K Q) (J : Type) where
  tail : Pt H →ₗ[ℝ] Pt K
  proj : J → (R → ℝ) →ₗ[ℝ] (Q → ℝ)
  rate : J → Pt H →ₗ[ℝ] ℝ
  tone : J → Pt H → ℝ
  paint : J → Pt K → Pt H
  place : Pt K → Pt H
  factor : ∀ b x, proj b (E.val x) = tone b x • C.val (tail x)
  affine : ∀ b x y t, tone b (x + t • y) = tone b x + t * rate b y
  color : ∀ b i x, tone b (paint i x) = if b = i then 1 else 0
  clear : ∀ b v, rate b (place v) = 0
  paint_tail : ∀ i x, tail (paint i x) = x
  place_tail : ∀ v, tail (place v) = v
  last : ∀ (i : J) w, (∀ b, b ≠ i → rate b w = 0) → rate i w = 0
  zero : ∀ v, (∀ b, rate b v = 0) → tail v = 0 → v = 0

namespace Split
variable (s : Split E C J) [Fintype R] [Fintype Q]

theorem first (b : J) (x u : Pt H) :
    s.proj b (E.der x u) =
      (s.rate b u) • C.val (s.tail x) + s.tone b x • C.der (s.tail x) (s.tail u) := by
  have h : HasDerivAt (fun t : ℝ => s.proj b (E.val (x+t • u)))
      (s.proj b (E.der x u)) 0 := by
    have hx : HasDerivAt (fun t : ℝ => E.val (x+t • u)) (E.der x u) 0 :=
      hasDerivAt_pi.mpr fun i => E.val_line x u i
    exact (s.proj b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hx
  simp_rw [s.factor,s.affine,map_add,map_smul] at h
  apply h.unique
  have ht : HasDerivAt (fun t : ℝ => C.val (s.tail x + t • s.tail u))
      (C.der (s.tail x) (s.tail u)) 0 :=
    hasDerivAt_pi.mpr fun i => C.val_line _ _ i
  rw [add_comm]
  simpa only [zero_mul,add_zero,zero_smul] using!
    (Chart.line (s.tone b x) (s.rate b u)).smul ht

theorem second (b : J) (x w : Pt H) (v : Pt K) :
    s.proj b (E.hess x (s.place v) w) =
      (s.rate b w) • C.der (s.tail x) v + s.tone b x • C.hess (s.tail x) v (s.tail w) := by
  have h : HasDerivAt (fun t : ℝ => s.proj b (E.der (x+t • w) (s.place v)))
      (s.proj b (E.hess x (s.place v) w)) 0 := by
    have hx : HasDerivAt (fun t : ℝ => E.der (x+t • w) (s.place v))
        (E.hess x (s.place v) w) 0 :=
      hasDerivAt_pi.mpr fun i => by simpa using E.der_line x (s.place v) w 0 i
    exact (s.proj b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hx
  simp_rw [s.first,s.clear,zero_smul,zero_add,s.affine,s.place_tail,map_add,map_smul] at h
  apply h.unique
  have ht : HasDerivAt (fun t : ℝ => C.der (s.tail x + t • s.tail w) v)
      (C.hess (s.tail x) v (s.tail w)) 0 :=
    hasDerivAt_pi.mpr fun i => by simpa using C.der_line (s.tail x) v (s.tail w) 0 i
  rw [add_comm]
  simpa only [zero_mul,add_zero,zero_smul] using!
    (Chart.line (s.tone b x) (s.rate b w)).smul ht

def stack (i : J) (z : Jet K) : Jet H := (s.paint i z.1,s.place z.2)

def short (b : J) (z : Jet K) (w : Local H) : Local K :=
  ((w.1.1 + s.rate b w.1.2,s.tail w.1.2 + s.rate b w.2 • z.2),s.tail w.2)

def small (b : J) (w : Local H) : Outer := (s.rate b w.1.2,s.rate b w.2)

theorem project (b i : J) (z : Jet K) (w : Local H) :
    s.proj b (main E (s.stack i z) w) =
      if i = b then main C z (s.short b z w) else side C z (s.small b w) := by
  simp only [stack,main_formula,tangent_apply,side_formula,map_add,map_smul,s.first,s.factor,
    s.second,s.paint_tail,s.color,short,small]
  by_cases h : i = b
  · subst i; simp [add_smul];abel
  simp [h,Ne.symm h]

end Split

end RankCompetition.TR05.Confluence.Band
