import TriangleShape
import CubicCritical

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem triangleNorm (I : Type*) [Fintype I] [DecidableEq I] : energy (triangle I) = 4 := by
  rw [triangle,normColumn,normAdjoin]
  simp [vMass,energy,mass]
  norm_num

theorem triangleZero (I : Type*) [Fintype I] [DecidableEq I] :
    graph (triangle I) = 0 := by
  funext k
  cases k with
  | none =>
    rw [triangle,graphHead,normAdjoin,cubicAdjoin]
    simp [vMass,cubic,rowMass,mass]
    norm_num
  | some i =>
    rw [triangle,graphRow]
    simp [graph,gram]

/-- Explicit normal chart. The tail array is allowed to use different
    values in slots not needed by the spectral calculation. -/
structure Peak (I : Type*) [DecidableEq I] where
  a : ℝ
  c : I → ℝ
  r : ℝ
  u : I → ℝ
  d : I → I → ℝ
  e : Cube I
  tangent : Option I → ℝ
  sorted : ∀ i, |c i| ≤ |a|
  tested : ∀ i, peakTest (tangent i)

def Peak.base (p : Peak I) : Cube (Option (Option I)) :=
  column (adjoin p.a p.c) (resid p.r p.u p.d p.e)

def Peak.val (p : Peak I) : Cube (Option (Option I))
  | some i, none, none | none, some i, none | none, none, some i => p.tangent i
  | i,j,k => p.base i j k

omit [Fintype I] in
theorem Peak.normal (p : Peak I) : p.val = p.base := by
  funext i j k
  cases i <;> cases j <;> cases k <;> first | rfl | exact peakZero (p.tested _)

theorem Peak.sharp (p : Peak I) (h : graph p.val=0) :
    4 ≤ energy p.val ∧ (energy p.val=4 ↔ p.val = triangle I) := by
  have hu : energy p.val ≤ 4 → p.val=triangle I := by
    intro he
    rw [p.normal] at h he ⊢
    exact shape p.sorted he (congrFun h none) (congrFun h (some none))
  constructor
  · by_contra! hsmall
    have hq := hu hsmall.le
    rw [hq,triangleNorm] at hsmall
    exact hsmall.false
  · exact ⟨fun h' => hu h'.le, fun h' => by rw [h',triangleNorm]⟩

theorem Peak.extract (p : Peak I) (ht : energy p.val<4) : graph p.val ≠ 0 := by
  intro h
  exact ht.not_ge (p.sharp h).1

end TriangleReturn
