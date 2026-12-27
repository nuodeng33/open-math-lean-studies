module

public import StructureCompetition.Physical45.UpperScale

/-! The twelve necessary upper equations hold before any division by k. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

def fiveTarget : Cubic := ![
  23392207123519680495850434267208443/17089883018904783156983047173219200,
  22420398002412767039775726045494247/8544941509452391578491523586609600,
  3345753535563215498255331679352537/2136235377363097894622880896652400,
  1205767673720038377114209058560083/267029422170387236827860112081550,
  -21890939790153255306603336995977321/17089883018904783156983047173219200,
  -3536345207569835748459265996033041/8544941509452391578491523586609600,
  3295370165301025248327000084580353/17089883018904783156983047173219200,
  1944404101764326586192530136058809/4272470754726195789245761793304800,
  314320082976921979518964359122679/267029422170387236827860112081550,
  4]

lemma five_top : fiveTarget 9 = 4 := by norm_num [fiveTarget]

structure CubicTests (f g : ℕ → ℝ) (α t e : ℝ) : Prop where
  row0 : (-1)*f 36 + (4)*g 36 + (-49255331191/183184128)*α +
    (-18689/516)*t + (-5)*e = -27877441933194668975098707252449157/17089883018904783156983047173219200
  row1 : (-1)*f 36 + (-1)*f 37 + (3)*g 36 +
    (4)*g 37 + (722765496949/47261505024)*α + (-4079945/133128)*t = 65145105549674724932233343978542247/8544941509452391578491523586609600
  row2 : (-1)*f 37 + (-1)*f 38 + (3)*g 37 +
    (4)*g 38 + (-1822588148885/23630752512)*α + (-716665/66564)*t = 3345753535563215498255331679352537/2136235377363097894622880896652400
  row3 : f 36 + (-1)*f 38 + (-1)*f 39 +
    (-1)*g 36 + (3)*g 38 + (4)*g 39 +
    (-5779574809787/47261505024)*α + (-3618497/133128)*t = 1205767673720038377114209058560083/267029422170387236827860112081550
  row4 : (-1)*f 36 + f 37 + (-1)*f 39 +
    (-1)*f 40 + (-1)*g 37 + (3)*g 39 +
    (749710316303/2953844064)*α + (525385/11094)*t = -21890939790153255306603336995977321/17089883018904783156983047173219200
  row5 : f 36 + (-1)*f 37 + f 38 +
    (-1)*f 40 + g 36 + (-1)*g 38 +
    (-1608044132563/11815376256)*α + (-485453/33282)*t = -3536345207569835748459265996033041/8544941509452391578491523586609600
  row6 : f 37 + (-1)*f 38 + f 39 +
    g 36 + g 37 + (-1)*g 39 +
    (213201583279/2953844064)*α + (166144/16641)*t = 3295370165301025248327000084580353/17089883018904783156983047173219200
  row7 : f 38 + (-1)*f 39 + f 40 +
    g 37 + g 38 + (-8721459691/11815376256)*α +
    (145567/33282)*t = 1944404101764326586192530136058809/4272470754726195789245761793304800
  row8 : f 39 + (-1)*f 40 + g 38 +
    g 39 + (-793928173/68694048)*α + (-436/129)*t = 314320082976921979518964359122679/267029422170387236827860112081550
  row9 : f 40 + g 39 + (-8/9)*t = 4
  row10 : g 39 + (-4/3)*t = 2
  row11 : f 39 + (-1)*g 39 + (-783751277/274776192)*α +
    (-671/387)*t + (-2)*e = 0

set_option maxHeartbeats 3500000 in
lemma cubic_tests {u : Eleven} {f g : ℕ → ℝ}
    (h : Rows u f g fiveTarget) (p : PureSolve u f g)
    (a : SolvedFirst u f g) (b : SolvedSecond u f g)
    (c : g 39 = -2*u 0*u 3 + 2*u 0*u 4 + 2*u 1*u 3 + 2*u 6)
    (d : f 39 = 2*u 1*u 5 + 2*u 2*u 4 + 2*u 7 - u 8*g 39)
    (r : u 6 = 1 + (7/3)*(u 0*u 3))
    (l : g 40 = 0) (z : f 41 = 0) :
    CubicTests f g (u 0^3) (u 0*u 3) (u 7) := by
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
  norm_num [fiveTarget,p.f0,p.f1,p.f2,p.f3,p.f4,p.f5,p.f6,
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

lemma Incidence.spine {z : Marks45.Chart} (h : Incidence z fiveTarget) :
    CubicTests (hi z) (lo z) (z.1 0^3) (z.1 0*z.1 3) (z.1 7) :=
  cubic_tests h.rows h.pure h.first h.second (head_39 h.roots).1
    (by rw [(head_39 h.roots).2,(head_39 h.roots).1]) (h.scale five_top)
    (head_40 h.roots).1 (by rw [(head_41 h.roots).2];ring)

end
end StructureCompetition.Physical45.Radial
