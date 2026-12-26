module

public import RankCompetition.TR05.FanPair

/-!
Recover the motions in the colliding slots and check the coordinate
support of each part, including the mixed second derivative.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices.Pair

variable [Fintype K] {C : Chart K Q} {e f : K} {q : Q}
  {T : (Q → ℝ) →ₗ[ℝ] (B → ℝ)} {g : K → B}
  (h : Pair C e f q T g)
include h

theorem first_off {g' : K → B} (he : ∀ i, i ≠ e → g' i = g i) (v : K → ℝ)
    {b : B} (hb : b ∉ Set.range g') :
    T (C.der 0 v) b = 0 := by
  by_cases hw : b ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hw
    by_cases hs : j = e
    · subst j
      exact h.corner_zero v
    exact False.elim (hb ⟨_,he j hs⟩)
  exact h.absent v hw

theorem second_off [Fintype Q] (v w : K → ℝ)
    {b : B} (hb : b ∉ Set.range g) :
    T (C.der 0 v + C.hess 0 (motion e f) w) b = 0 := by
  rw [map_add,Pi.add_apply,h.absent v hb,zero_add]
  exact kill_hess C ((LinearMap.proj b).comp T) (fun r hr => h.support r hr b hb) _ _

theorem recover (v w : K → ℝ) (hv : v e = 0) (hw : T (C.der 0 w) = 0)
    (hz : T (C.der 0 v + C.hess 0 (motion e f) w) = 0) :
    v = 0 ∧ w = 0 := by
  have h₁ := h.along w hw
  have he : w e = 0 := by
    rw [h₁,Chart.hess_smul,map_add,map_smul,h.sees] at hz
    have hu := congrFun hz (g e)
    simp only [Pi.add_apply,h.corner_zero,Pi.smul_apply,at_delta,smul_eq_mul,Pi.zero_apply] at hu
    linarith
  have hw' : w = 0 := by simpa only [he,zero_smul] using h₁
  rw [hw',Chart.hess_zero,add_zero] at hz
  exact ⟨by simpa only [hv,zero_smul] using h.along v hz,hw'⟩

end Vertices.Pair

end RankCompetition.TR05.Fan
