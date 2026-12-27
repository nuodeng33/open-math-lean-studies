module

public import StructureCompetition.Physical45.FiveFrame

/-! Both central factors in all four layers of the nilpotent model. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

def sextic (k : ℝ) : ℕ → ℝ
  | 0 => 4
  | 1 => 3
  | 3 => -1
  | 5 => 1
  | 6 => 1
  | 12 => (29/12)*k
  | 13 => (869/258)*k
  | 14 => (953/516)*k
  | 15 => (407/258)*k
  | 16 => (-499/258)*k
  | 17 => (-2/3)*k
  | 24 => (92924304728018096586933593443/22252598185815124687075252608)*k^2
  | 25 => (-44491833498009797565046122491/2781574773226890585884406576)*k^2
  | 26 => (-190178275123031212297868384183/22252598185815124687075252608)*k^2
  | 27 => (-797260076882804411954726519/695393693306722646471101644)*k^2
  | 28 => (819339313885887921193764901/258751141695524705663665728)*k^2
  | 29 => (22267421887161851952353000651/5563149546453781171768813152)*k^2
  | 36 => 89022163808529675477511791258312371/187988713207952614726813518905411200
  | 37 => -46004832954074789092218834839381389/46997178301988153681703379726352800
  | 38 => 1538942373338378372786613579100761/11749294575497038420425844931588200
  | 39 => 111795691838762209630052432289216/58746472877485192102129224657941
  | 40 => 119407944037266303472160807371868/58746472877485192102129224657941
  | _ => 0

def quintic (k : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 12 => (-769/86)*k
  | 13 => (2981/516)*k
  | 14 => (-889/258)*k
  | 15 => (155/258)*k
  | 16 => (2/3)*k
  | 24 => (42882460103810065515328780531/3708766364302520781179208768)*k^2
  | 25 => (686621829795288458332489135/517502283391049411327331456)*k^2
  | 26 => (-9131906988630444749214458393/2781574773226890585884406576)*k^2
  | 27 => (58783118870624254906319056885/11126299092907562343537626304)*k^2
  | 28 => (-22267421887161851952353000651/5563149546453781171768813152)*k^2
  | 36 => -13940137637688017637910095713658989/187988713207952614726813518905411200
  | 37 => 57646152229471295493336457218514351/46997178301988153681703379726352800
  | 38 => -2062700584584789322900291206352681/2937323643874259605106461232897050
  | 39 => 111747950908082626400551375147924/58746472877485192102129224657941
  | _ => 0

private theorem hi_zero (z : Marks45.Chart) (n : ℕ) (hn : 24 < degreeAt n) : hi z n = 0 := by
  exact (hi_eq z n).trans (ite_eq_right (not_le.mpr hn))
private theorem lo_zero (z : Marks45.Chart) (n : ℕ) (hn : 20 < degreeAt n) : lo z n = 0 := by
  exact (lo_eq z n).trans (ite_eq_right (not_le.mpr hn))

/- All coefficients in the four actual nilpotent layers are forced by the full original incidence system on the central shape. No enumerated mark data are assumed. -/
set_option maxHeartbeats 3000000 in
theorem Incidence.five_factors {z : Marks45.Chart} (h : Incidence z fiveTarget) (n : ℕ) (hn : n < 48) :
  hi z n = sextic (z.1 0) n ∧ lo z n = quintic (z.1 0) n := by
  interval_cases n
  · constructor
    · exact h.pure.f0
    · exact h.pure.g0
  · constructor
    · exact h.pure.f1
    · exact h.pure.g1
  · constructor
    · exact h.pure.f2
    · exact h.pure.g2
  · constructor
    · exact h.pure.f3
    · exact h.pure.g3
  · constructor
    · exact h.pure.f4
    · exact h.pure.g4
  · constructor
    · exact h.pure.f5
    · exact h.pure.g5
  · constructor
    · exact h.pure.f6
    · exact lo_zero z 6 (by decide)
  · constructor
    · exact hi_zero z 7 (by decide)
    · exact lo_zero z 7 (by decide)
  · constructor
    · exact hi_zero z 8 (by decide)
    · exact lo_zero z 8 (by decide)
  · constructor
    · exact hi_zero z 9 (by decide)
    · exact lo_zero z 9 (by decide)
  · constructor
    · exact hi_zero z 10 (by decide)
    · exact lo_zero z 10 (by decide)
  · constructor
    · exact hi_zero z 11 (by decide)
    · exact lo_zero z 11 (by decide)
  · constructor
    · rw [h.first.f12]; norm_num [sextic]
    · rw [h.first.g12]; norm_num [quintic]
  · constructor
    · rw [h.first.f13]; norm_num [sextic]
    · rw [h.first.g13]; norm_num [quintic]
  · constructor
    · rw [h.first.f14]; norm_num [sextic]
    · rw [h.first.g14]; norm_num [quintic]
  · constructor
    · rw [h.first.f15]; norm_num [sextic]
    · rw [h.first.g15]; norm_num [quintic]
  · constructor
    · rw [h.first.f16]; norm_num [sextic]
    · rw [h.first.high]; norm_num [quintic];ring
  · constructor
    · rw [h.first.f17]; norm_num [sextic]
    · exact lo_zero z 17 (by decide)
  · constructor
    · exact hi_zero z 18 (by decide)
    · exact lo_zero z 18 (by decide)
  · constructor
    · exact hi_zero z 19 (by decide)
    · exact lo_zero z 19 (by decide)
  · constructor
    · exact hi_zero z 20 (by decide)
    · exact lo_zero z 20 (by decide)
  · constructor
    · exact hi_zero z 21 (by decide)
    · exact lo_zero z 21 (by decide)
  · constructor
    · exact hi_zero z 22 (by decide)
    · exact lo_zero z 22 (by decide)
  · constructor
    · exact hi_zero z 23 (by decide)
    · exact lo_zero z 23 (by decide)
  · constructor
    · rw [h.second.f24,h.n];norm_num [sextic,slope5];ring
    · rw [h.second.g24,h.n];norm_num [quintic,slope5];ring
  · constructor
    · rw [h.second.f25,h.n];norm_num [sextic,slope5];ring
    · rw [h.second.g25,h.n];norm_num [quintic,slope5];ring
  · constructor
    · rw [h.second.f26,h.n];norm_num [sextic,slope5];ring
    · rw [h.second.g26,h.n];norm_num [quintic,slope5];ring
  · constructor
    · rw [h.second.f27,h.n];norm_num [sextic,slope5];ring
    · rw [h.second.g27,h.n];norm_num [quintic,slope5];ring
  · constructor
    · rw [h.second.f28,h.n];norm_num [sextic,slope5];ring
    · rw [h.second.high,h.n];norm_num [quintic,slope5];ring
  · constructor
    · rw [h.second.f29,h.n];norm_num [sextic,slope5];ring
    · exact lo_zero z 29 (by decide)
  · constructor
    · exact hi_zero z 30 (by decide)
    · exact lo_zero z 30 (by decide)
  · constructor
    · exact hi_zero z 31 (by decide)
    · exact lo_zero z 31 (by decide)
  · constructor
    · exact hi_zero z 32 (by decide)
    · exact lo_zero z 32 (by decide)
  · constructor
    · exact hi_zero z 33 (by decide)
    · exact lo_zero z 33 (by decide)
  · constructor
    · exact hi_zero z 34 (by decide)
    · exact lo_zero z 34 (by decide)
  · constructor
    · exact hi_zero z 35 (by decide)
    · exact lo_zero z 35 (by decide)
  · constructor
    · exact h.spine.solve.f36
    · exact h.spine.solve.g36
  · constructor
    · exact h.spine.solve.f37
    · exact h.spine.solve.g37
  · constructor
    · exact h.spine.solve.f38
    · exact h.spine.solve.g38
  · constructor
    · exact h.spine.solve.f39
    · exact h.spine.solve.g39
  · constructor
    · exact h.spine.solve.f40
    · exact (head_40 h.roots).1
  · constructor
    · simpa [sextic] using (head_41 h.roots).2
    · exact lo_zero z 41 (by decide)
  · constructor
    · exact hi_zero z 42 (by decide)
    · exact lo_zero z 42 (by decide)
  · constructor
    · exact hi_zero z 43 (by decide)
    · exact lo_zero z 43 (by decide)
  · constructor
    · exact hi_zero z 44 (by decide)
    · exact lo_zero z 44 (by decide)
  · constructor
    · exact hi_zero z 45 (by decide)
    · exact lo_zero z 45 (by decide)
  · constructor
    · exact hi_zero z 46 (by decide)
    · exact lo_zero z 46 (by decide)
  · constructor
    · exact hi_zero z 47 (by decide)
    · exact lo_zero z 47 (by decide)
theorem Incidence.five_arm {z : Marks45.Chart} (h : Incidence z fiveTarget)
 {v : ℝ} (hv : root z v) (n : ℕ) (hn : n<48) :
 arm z.1 (interpolate z v) v n =
  quintic (z.1 0) n + v*(sextic (z.1 0) n - quintic (z.1 0) n) := by
 obtain ⟨hf,hg⟩ := h.five_factors n hn
 rw [arm_row hv,hf,hg,h.pure.a]
 ring
#print axioms Incidence.five_factors
#print axioms Incidence.five_arm

end
end StructureCompetition.Physical45.Radial

