module

public import StructureCompetition.Physical45.PureSolve
public import StructureCompetition.Physical45.EquationsFirst

/-! The first lower system on the exact central shape, with no division by k. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

structure SolvedFirst (u : Eleven) (f g : ℕ → ℝ) : Prop where
  f12 : f 12 = (29/12)*(u 0)
  f13 : f 13 = (869/258)*(u 0)
  f14 : f 14 = (953/516)*(u 0)
  f15 : f 15 = (407/258)*(u 0)
  f16 : f 16 = (-499/258)*(u 0)
  f17 : f 17 = (-2/3)*(u 0)
  g12 : g 12 = (-769/86)*(u 0)
  g13 : g 13 = (2981/516)*(u 0)
  g14 : g 14 = (-889/258)*(u 0)
  g15 : g 15 = (155/258)*(u 0)
  res : u 2 = (-671/516)*(u 0)
  lead : u 1 = -u 0/3
  high : g 16 = 2*u 0/3

set_option maxHeartbeats 5000000 in
lemma solveFirst {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}
    (h : Rows u f g w) (p : PureSolve u f g)
    (eg : g 16 = u 0 + u 1)
    (ef : f 16 = 2*u 2 - u 8*(u 0 + u 1))
    (et : f 17 = 2*u 1) :
    SolvedFirst u f g := by
  have e1 := h.r5
  have e2 := h.r9
  have e3 := h.r13
  have e4 := h.r17
  have e5 := h.r21
  have e6 := h.r25
  have e7 := h.r29
  have e8 := h.r33
  have e9 := h.r37
  have e10 := h.r41
  have high : u 1 = -u 0/3 := by
    have top := e10
    rw [p.f6,p.g5,eg,et] at top
    linarith only [top]
  have upper : g 16 = 2*u 0/3 := by rw [eg,high];ring
  norm_num [p.f0,p.f1,p.f2,p.f3,p.f4,p.f5,p.f6,p.g0,
    p.g1,p.g2,p.g3,p.g4,p.g5,p.a,p.r,p.s,
    upper,high] at ef e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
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

lemma Incidence.first {z : Marks45.Chart} {w : Cubic} (h : Incidence z w) :
    SolvedFirst z.1 (hi z) (lo z) :=
  solveFirst h.rows h.pure (head_16 h.roots).1
    (by rw [(head_16 h.roots).2]) (by rw [(head_17 h.roots).2];ring)

end
end StructureCompetition.Physical45.Radial
