module
public import StructureCompetition.Physical45.FiveNormalized
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
def dd (v : ℝ) : ℝ := 40*v^2-31*v+25
theorem dd_pos (v : ℝ) : 0 < dd v := by unfold dd;nlinarith [sq_nonneg (v-31/80)]
def ix0 (v : ℝ) : ℝ := 31/100 - 2*v/5
def ix1 (v z : ℝ) : ℝ := -v*z + 7*v/5 - 131/100
def ix3 (v z : ℝ) : ℝ := (160*v^3*z/3 - 224*v^3/3 - 124*v^2*z/3 - 125512*v^2/645 + 100*v*z/3 + 6262541*v/25800 + 5447/258)/dd v
def ix4 (v z : ℝ) : ℝ := (-160*v^2*z/3 + 21208*v^2/129 + 124*v*z/3 + 102443*v/645 - 100*z/3 - 1830323/8600)/dd v
def ix5 (v z : ℝ) : ℝ := (-111337109435809259761765003255*v^3*z/347696846653361323235550822 + 155871953210132963666471004557*v^3/347696846653361323235550822 + 690290078502017410522943020181*v^2*z/2781574773226890585884406576 - 277953130813646472801813067331*v^2/646877854238811764159164320 - 556685547179046298808825016275*v*z/2781574773226890585884406576 - 86758899563625974366750394847331*v/1112629909290756234353762630400 + 9381452320890515758196819982217/44505196371630249374150505216)/dd v
def ix6 (v z : ℝ) : ℝ := (111337109435809259761765003255*v^2*z/347696846653361323235550822 - 726246783499856484277104399311*v^2/695393693306722646471101644 - 690290078502017410522943020181*v*z/2781574773226890585884406576 + 794954096170805147766135255199*v/646877854238811764159164320 + 556685547179046298808825016275*z/2781574773226890585884406576 - 51547416621964214256792784566533/92719159107563019529480219200)/dd v
def ix7 (v z : ℝ) : ℝ := -4*v^2*z/5 + 28*v^2/25 + 31*v*z/50 - 979*v/250 - z/2 + 9061/5000
def ix8 (v z : ℝ) : ℝ := 2*v^3*z^2/5 - 28*v^3*z/25 + 98*v^3/125 - 31*v^2*z^2/100 + 479*v^2*z/250 - 5187*v^2/2500 + v*z^2/4 - 7561*v*z/5000 + 11397*v/6250 + 131*z/200 - 531991/1000000
variable {d : Thirteen} {v : ℝ}
private theorem read1 (h0 : d 0 = ix0 v)
 (E4 : matchLower d v 4) : d 1 = ix1 v (d 2) := by
  unfold matchLower markTarget at E4
  rw [arm_4] at E4
  norm_num [shared5,quintic,sextic] at E4
  simp only [h0] at E4
  linear_combination (norm := (unfold ix1 ix0;ring)) E4

private theorem read7 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2))
 (E3 : matchLower d v 3) : d 7 = ix7 v (d 2) := by
  unfold matchLower markTarget at E3
  rw [arm_3] at E3
  norm_num [shared5,quintic,sextic] at E3
  simp only [h0,h1] at E3
  linear_combination (norm := (unfold ix7 ix0 ix1;ring)) E3

private theorem read8 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2))
 (E2 : matchLower d v 2) : d 8 = ix8 v (d 2) := by
  unfold matchLower markTarget at E2
  rw [arm_2] at E2
  norm_num [shared5,quintic,sextic] at E2
  simp only [h0,h1] at E2
  linear_combination (norm := (unfold ix8 ix0 ix1;ring)) E2

private theorem read3 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2)) (h7 : d 7 = ix7 v (d 2))
 (E15 : matchLower d v 15) (E14 : matchLower d v 14) : d 3 = ix3 v (d 2) := by
  unfold matchLower markTarget at E15
  rw [arm_15] at E15
  norm_num [shared5,quintic,sextic] at E15
  simp only [h0,h1] at E15
  unfold matchLower markTarget at E14
  rw [arm_14] at E14
  norm_num [shared5,quintic,sextic] at E14
  simp only [h0,h1,h7] at E14
  have hn : dd v ≠ 0 := ne_of_gt (dd_pos _)
  linear_combination (norm := (unfold ix3 ix0 ix1 ix7;field_simp [hn];unfold dd;ring)) (25/dd v)*E15 - (50*v/dd v)*E14

private theorem read4 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2)) (h7 : d 7 = ix7 v (d 2))
 (E15 : matchLower d v 15) (E14 : matchLower d v 14) : d 4 = ix4 v (d 2) := by
  unfold matchLower markTarget at E15
  rw [arm_15] at E15
  norm_num [shared5,quintic,sextic] at E15
  simp only [h0,h1] at E15
  unfold matchLower markTarget at E14
  rw [arm_14] at E14
  norm_num [shared5,quintic,sextic] at E14
  simp only [h0,h1,h7] at E14
  have hn : dd v ≠ 0 := ne_of_gt (dd_pos _)
  linear_combination (norm := (unfold ix4 ix0 ix1 ix7;field_simp [hn];unfold dd;ring)) (-100*ix0 v/dd v)*E15+(50/dd v)*E14

private theorem read5 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2)) (h7 : d 7 = ix7 v (d 2)) (h3 : d 3 = ix3 v (d 2)) (h4 : d 4 = ix4 v (d 2))
 (E27 : matchLower d v 27) (E26 : matchLower d v 26) : d 5 = ix5 v (d 2) := by
  unfold matchLower markTarget at E27
  rw [arm_27] at E27
  norm_num [shared5,quintic,sextic] at E27
  simp only [h0,h1] at E27
  unfold matchLower markTarget at E26
  rw [arm_26] at E26
  norm_num [shared5,quintic,sextic] at E26
  simp only [h0,h1,h7,h3,h4] at E26
  have hn : dd v ≠ 0 := ne_of_gt (dd_pos _)
  linear_combination (norm := (unfold ix5 ix0 ix1 ix7 ix3 ix4;field_simp [hn];unfold dd;ring)) (25/dd v)*E27 - (50*v/dd v)*E26

private theorem read6 (h0 : d 0 = ix0 v) (h1 : d 1 = ix1 v (d 2)) (h7 : d 7 = ix7 v (d 2)) (h3 : d 3 = ix3 v (d 2)) (h4 : d 4 = ix4 v (d 2))
 (E27 : matchLower d v 27) (E26 : matchLower d v 26) : d 6 = ix6 v (d 2) := by
  unfold matchLower markTarget at E27
  rw [arm_27] at E27
  norm_num [shared5,quintic,sextic] at E27
  simp only [h0,h1] at E27
  unfold matchLower markTarget at E26
  rw [arm_26] at E26
  norm_num [shared5,quintic,sextic] at E26
  simp only [h0,h1,h7,h3,h4] at E26
  have hn : dd v ≠ 0 := ne_of_gt (dd_pos _)
  linear_combination (norm := (unfold ix6 ix0 ix1 ix7 ix3 ix4;field_simp [hn];unfold dd;ring)) (-100*ix0 v/dd v)*E27+(50/dd v)*E26
theorem readNormalized (h0 : d 0=ix0 v) (hm : ∀ n∈lowerIndices, matchLower d v n) :
  d 1=ix1 v (d 2) ∧ d 7=ix7 v (d 2) ∧ d 8=ix8 v (d 2) ∧
  d 3=ix3 v (d 2) ∧ d 4=ix4 v (d 2) ∧ d 5=ix5 v (d 2) ∧ d 6=ix6 v (d 2) := by
  have h1 := read1 h0 (hm 4 (by decide))
  have h7 := read7 h0 h1 (hm 3 (by decide))
  have h8 := read8 h0 h1 (hm 2 (by decide))
  have h3 := read3 h0 h1 h7 (hm 15 (by decide)) (hm 14 (by decide))
  have h4 := read4 h0 h1 h7 (hm 15 (by decide)) (hm 14 (by decide))
  have h5 := read5 h0 h1 h7 h3 h4 (hm 27 (by decide)) (hm 26 (by decide))
  have h6 := read6 h0 h1 h7 h3 h4 (hm 27 (by decide)) (hm 26 (by decide))
  exact ⟨h1,h7,h8,h3,h4,h5,h6⟩
#print axioms readNormalized
end
end StructureCompetition.Physical45.Radial

