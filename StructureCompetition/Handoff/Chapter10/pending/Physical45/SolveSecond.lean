module

public import StructureCompetition.Physical45.SolveFirst
public import StructureCompetition.Physical45.EquationsSecond

/-! The second lower system on the exact central shape, with no division by k. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

structure SolvedSecond (u : Eleven) (f g : ℕ → ℝ) : Prop where
  f24 : f 24 = (29/12)*(u 3) + (79602215/4260096)*(u 0)^2
  f25 : f 25 = (869/258)*(u 3) + (387211765/91592064)*(u 0)^2
  f26 : f 26 = (953/516)*(u 3) + (51748235/20353792)*(u 0)^2
  f27 : f 27 = (407/258)*(u 3) + (762497903/91592064)*(u 0)^2
  f28 : f 28 = (-499/258)*(u 3) + (-85952709/10176896)*(u 0)^2
  f29 : f 29 = (-2/3)*(u 3)
  g24 : g 24 = (-769/86)*(u 3) + (-428696081/10176896)*(u 0)^2
  g25 : g 25 = (2981/516)*(u 3) + (6596951591/183184128)*(u 0)^2
  g26 : g 26 = (-889/258)*(u 3) + (-2195570761/91592064)*(u 0)^2
  g27 : g 27 = (155/258)*(u 3) + (814281965/91592064)*(u 0)^2
  res : u 5 = (-671/516)*(u 3) + (-783751277/183184128)*(u 0)^2
  lead : u 4 = -u 3/3
  high : g 28 = 2*u 3/3

set_option maxHeartbeats 5000000 in
lemma solveSecond {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}
    (h : Rows u f g w) (p : PureSolve u f g) (d : SolvedFirst u f g)
    (eg : g 28 = u 3 + u 4)
    (ef : f 28 = 2*u 5 + u 1^2 - u 8*(u 3 + u 4))
    (et : f 29 = 2*u 4) :
    SolvedSecond u f g := by
  have e1 := h.r6
  have e2 := h.r10
  have e3 := h.r14
  have e4 := h.r18
  have e5 := h.r22
  have e6 := h.r26
  have e7 := h.r30
  have e8 := h.r34
  have e9 := h.r38
  have e10 := h.r42
  have high : u 4 = -u 3/3 := by
    have top := e10
    rw [p.f6,p.g5,eg,et] at top
    linarith only [top]
  have upper : g 28 = 2*u 3/3 := by rw [eg,high];ring
  norm_num [p.f0,p.f1,p.f2,p.f3,p.f4,p.f5,p.f6,p.g0,
    p.g1,p.g2,p.g3,p.g4,p.g5,p.a,p.r,p.s,
    upper,high,d.f12,d.f13,d.f14,d.f15,d.f16,d.f17,
    d.g12,d.g13,d.g14,d.g15,d.res,d.lead,d.high] at ef e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,high,upper⟩
  · linear_combination (1/8) * e1 + (-1/2) * e2 + (9/16) * e3 +
      (-9/16) * e4 + (3/16) * e6 + (1/4) * e7 +
      (1/16) * e8 + (-7/16) * e9 + (-5/16) * e10 +
      (-5/16) * ef
  · linear_combination (27/172) * e1 + (-26/43) * e2 + (123/344) * e3 +
      (-91/344) * e4 + (-20/43) * e5 + (121/344) * e6 +
      (49/86) * e7 + (107/344) * e8 + (-205/344) * e9 +
      (-351/344) * e10 + (-135/344) * ef
  · linear_combination (21/344) * e1 + (-25/86) * e2 + (-19/688) * e3 +
      (-109/688) * e4 + (-3/43) * e5 + (-97/688) * e6 +
      (105/172) * e7 + (389/688) * e8 + (-83/688) * e9 +
      (-617/688) * e10 + (-105/688) * ef
  · linear_combination (17/172) * e1 + (-10/43) * e2 + (1/344) * e3 +
      (-121/344) * e4 + (-11/43) * e5 + (-13/344) * e6 +
      (-1/86) * e7 + (233/344) * e8 + (113/344) * e9 +
      (-221/344) * e10 + (-85/344) * ef
  · linear_combination (-35/172) * e1 + (13/43) * e2 + (-83/344) * e3 +
      (67/344) * e4 + (10/43) * e5 + (47/344) * e6 +
      (-3/86) * e7 + (-75/344) * e8 + (253/344) * e9 +
      (455/344) * e10 + (175/344) * ef
  · linear_combination 1 * e10
  · linear_combination (-127/172) * e1 + (57/43) * e2 + (-311/344) * e3 +
      (479/344) * e4 + (67/43) * e5 + (259/344) * e6 +
      (-33/86) * e7 + (-223/344) * e8 + (289/344) * e9 +
      (1307/344) * e10 + (635/344) * ef
  · linear_combination (257/344) * e1 + (-93/86) * e2 + (521/688) * e3 +
      (-777/688) * e4 + (-49/43) * e5 + (-237/688) * e6 +
      (81/172) * e7 + (305/688) * e8 + (-295/688) * e9 +
      (-1621/688) * e10 + (-1285/688) * ef
  · linear_combination (-87/172) * e1 + (36/43) * e2 + (-167/344) * e3 +
      (255/344) * e4 + (31/43) * e5 + (107/344) * e6 +
      (-5/86) * e7 + (-39/344) * e8 + (49/344) * e9 +
      (443/344) * e10 + (435/344) * ef
  · linear_combination (35/172) * e1 + (-13/43) * e2 + (83/344) * e3 +
      (-67/344) * e4 + (-10/43) * e5 + (-47/344) * e6 +
      (3/86) * e7 + (75/344) * e8 + (91/344) * e9 +
      (-111/344) * e10 + (-175/344) * ef
  · linear_combination (-35/344) * e1 + (13/86) * e2 + (-83/688) * e3 +
      (67/688) * e4 + (5/43) * e5 + (47/688) * e6 +
      (-3/172) * e7 + (-75/688) * e8 + (253/688) * e9 +
      (455/688) * e10 + (-169/688) * ef

lemma Incidence.second {z : Marks45.Chart} {w : Cubic} (h : Incidence z w) :
    SolvedSecond z.1 (hi z) (lo z) :=
  solveSecond h.rows h.pure h.first (head_28 h.roots).1
    (by rw [(head_28 h.roots).2];ring) (by rw [(head_29 h.roots).2];ring)

end
end StructureCompetition.Physical45.Radial
