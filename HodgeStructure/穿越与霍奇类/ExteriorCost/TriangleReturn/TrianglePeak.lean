import TriangleSort

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

def Top (t : Tri E) (y : E) : Prop :=
  ‖y‖=1 ∧ t y y y=1 ∧ ∀ u : E, (t u u u)^2 ≤ (‖u‖^2)^3

theorem tangentExpansion {t : Tri E} (ht : Symmetric t) {y : E} (hy : Top t y)
    (u : E) (a : ℝ) :
    t (y+a • u) (y+a • u) (y+a • u) =
      1+3*t u y y*a+3*t y u u*a^2+t u u u*a^3 := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hy.2.1,ht.back y y u,ht.front y u y,ht.back u u y,ht.front u y u]
  ring

theorem tangentTest {t : Tri E} (ht : Symmetric t) {y : E} (hy : Top t y)
    (u : E) (hu : ‖u‖=1) (ho : ⟪y,u⟫=0) : CubicReturn.peakTest (t u y y) := by
  refine ⟨3*t y u u,t u u u,?_⟩
  intro a
  rw [← tangentExpansion ht hy]
  have he : ‖y+a • u‖^2 = 1+a^2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y u,ho,real_inner_self_eq_norm_sq,hy.1,norm_smul,hu,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  rw [←he]
  exact hy.2.2 _

variable [DecidableEq I]

def fromAxes (t : Tri E) (b : OrthonormalBasis (Option (Option I)) ℝ E)
    (y : E) (a : ℝ) (c : I → ℝ) (ht : Symmetric t) (hy : Top t y) (hb : b none=y)
    (hs : ∀ i, |c i| ≤ |a|) : Peak I where
  a := a
  c := c
  r := t (b (some none)) (b (some none)) (b (some none))
  u i := t (b (some none)) (b (some none)) (b (some (some i)))
  d i j := t (b (some none)) (b (some (some i))) (b (some (some j)))
  e i j k := t (b (some (some i))) (b (some (some j))) (b (some (some k)))
  tangent i := t (b (some i)) y y
  sorted := hs
  tested i := tangentTest ht hy _ (b.orthonormal.norm_eq_one (some i))
    (by rw [←hb]; exact b.inner_eq_zero (by simp))

end TriangleReturn
