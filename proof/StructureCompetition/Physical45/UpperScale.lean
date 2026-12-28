module

public import StructureCompetition.Physical45.SolveSecond
public import StructureCompetition.Physical45.EquationsThird

/-! The leading cubic fixes g even when k is zero. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

lemma scale {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}
    (h : Rows u f g w) (top : w 9 = 4) (p : PureSolve u f g) (a : SolvedFirst u f g)
    (b : SolvedSecond u f g) (l : g 40 = 0) (z : f 41 = 0)
    (c : g 39 = -2*u 0*u 3 + 2*u 0*u 4 + 2*u 1*u 3 + 2*u 6)
    (d : f 40 = -4*u 0*u 3 + 2*u 0*u 4 + 2*u 1*u 3 + 2*u 1*u 4 + 2*u 6) :
    u 6 = 1 + (7/3)*(u 0*u 3) := by
  have e := h.r39
  rw [top,l,z,c,d,p.f6,p.g5,a.f17,b.f29,a.high,b.high,a.lead,b.lead] at e
  linear_combination e/4

lemma Incidence.scale {z : Marks45.Chart} {w : Cubic} (h : Incidence z w) (top : w 9 = 4) :
    z.1 6 = 1 + (7/3)*(z.1 0*z.1 3) :=
  Radial.scale h.rows top h.pure h.first h.second (head_40 h.roots).1
    (by rw [(head_41 h.roots).2];ring) (head_39 h.roots).1
    (by rw [(head_40 h.roots).2];ring)

end
end StructureCompetition.Physical45.Radial
