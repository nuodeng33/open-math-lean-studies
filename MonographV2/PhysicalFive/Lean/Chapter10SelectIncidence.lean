import StructureCompetition.Physical45.UpperScale
import Chapter10SelectTable
import Chapter10SelectCluster

/-! The twelve affine rows as consequences of the raw incidence equations,
before any division by the first-layer scale. -/

namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
open CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000

set_option maxHeartbeats 3500000 in
lemma cubic_tests_any {w : Cubic} {u : Eleven} {f g : ℕ → ℝ}
    (h : Rows u f g w) (p : PureSolve u f g)
    (a : SolvedFirst u f g) (b : SolvedSecond u f g)
    (c : g 39 = -2*u 0*u 3 + 2*u 0*u 4 + 2*u 1*u 3 + 2*u 6)
    (d : f 39 = 2*u 1*u 5 + 2*u 2*u 4 + 2*u 7 - u 8*g 39)
    (r : u 6 = 1 + (7/3)*(u 0*u 3))
    (l : g 40 = 0) (z : f 41 = 0) :
    CompensationRoots.Selection.System w f g (u 0^3) (u 0*u 3) (u 7) := by
  have v0 := h.r3
  have v1 := h.r7
  have v2 := h.r11
  have v3 := h.r15
  have v4 := h.r19
  have v5 := h.r23
  have v6 := h.r27
  have v7 := h.r31
  have v8 := h.r35
  have v9 := h.r39
  norm_num [p.f0,p.f1,p.f2,p.f3,p.f4,p.f5,p.f6,
    p.g0,p.g1,p.g2,p.g3,p.g4,p.g5,p.a,p.r,
    p.s,a.f12,a.f13,a.f14,a.f15,a.f16,a.f17,a.g12,
    a.g13,a.g14,a.g15,a.res,a.lead,a.high,b.f24,b.f25,
    b.f26,b.f27,b.f28,b.f29,b.g24,b.g25,b.g26,b.g27,
    b.res,b.lead,b.high,r,l,z] at c d v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination v0
  · linear_combination v1
  · linear_combination v2
  · linear_combination v3
  · linear_combination v4
  · linear_combination v5
  · linear_combination v6
  · linear_combination v7
  · linear_combination v8
  · linear_combination v9
  · linear_combination c
  · linear_combination d

lemma Incidence.all_rows {z : Marks45.Chart} {w : Cubic} (h : Incidence z w) (top : w 9 = 4) :
    CompensationRoots.Selection.System w (hi z) (lo z) (z.1 0^3) (z.1 0*z.1 3) (z.1 7) :=
  cubic_tests_any h.rows h.pure h.first h.second (head_39 h.roots).1
    (by rw [(head_39 h.roots).2,(head_39 h.roots).1]) (h.scale top)
    (head_40 h.roots).1 (by rw [(head_41 h.roots).2];ring)

theorem Incidence.central_parameters {z : Marks45.Chart} {p : Datum} {y : ℝ}
    (h : Incidence z (p.target y)) :
    Same (hi z) (lo z) (z.1 0 ^ 3) (z.1 0 * z.1 3) (z.1 7) (p.left y) (p.right y)
      p.a p.l p.e :=
  CompensationRoots.Selection.unique (h.all_rows (target_top p y)) (target_system p y)

theorem Incidence.unscaled_nonzero {z : Marks45.Chart} {p : Datum} {y : ℝ}
    (h : Incidence z (p.target y)) (hg : Good p.param) : z.1 0 ≠ 0 := by
  have ha : 0 < p.a := hg.1
  intro hz
  have e := h.central_parameters.α
  rw [hz, zero_pow (by decide : 3 ≠ 0)] at e
  exact ha.ne e

theorem Incidence.shared_any {z q : Marks45.Chart} {p : Datum} {y : ℝ} (hg : Good p.param)
    (h : Incidence z (p.target y)) (b : Incidence q (p.target y)) : z.1 = q.1 := by
  have k : z.1 0 = q.1 0 := (Odd.strictMono_pow (by decide : Odd 3)).injective
    (h.central_parameters.α.trans b.central_parameters.α.symm)
  have n : z.1 3 = q.1 3 := by
    apply mul_left_cancel₀ (h.unscaled_nonzero hg)
    rw [h.central_parameters.t,k,b.central_parameters.t]
  funext i
  fin_cases i
  · exact k
  · exact h.first.lead.trans ((congrArg (fun c : ℝ => -c/3) k).trans b.first.lead.symm)
  · change z.1 2 = q.1 2
    rw [h.first.res,b.first.res,k]
  · exact n
  · exact h.second.lead.trans ((congrArg (fun c : ℝ => -c/3) n).trans b.second.lead.symm)
  · change z.1 5 = q.1 5
    rw [h.second.res,b.second.res,n,k]
  · change z.1 6 = q.1 6
    rw [h.scale (target_top p y),b.scale (target_top p y),k,n]
  · exact h.central_parameters.e.trans b.central_parameters.e.symm
  · exact h.pure.a.trans b.pure.a.symm
  · exact h.pure.r.trans b.pure.r.symm
  · exact h.pure.s.trans b.pure.s.symm

#print axioms Incidence.central_parameters
#print axioms Incidence.unscaled_nonzero
#print axioms Incidence.shared_any
end
end StructureCompetition.Physical45.Radial
