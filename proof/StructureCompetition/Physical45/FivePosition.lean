module
public import StructureCompetition.Physical45.FiveRead
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
def posF0 (v : ℝ) : ℝ := 1078*v^3/375 - 12551*v^2/322500 - 6448277*v/6450000 - 243518759/64500000
def posF1 (v : ℝ) : ℝ := -308*v^3/75 + 52217*v^2/32250 + 670769*v/1290000 + 671/258
def posF2 (v : ℝ) : ℝ := 22*v^3/15 - 341*v^2/300 + 11*v/12
def posG0 (v : ℝ) : ℝ := 1977141397*v^2/47704200 - 2929073905747*v/91592064000 - 21100807517317/1831841280000
def posG1 (v : ℝ) : ℝ := -282448771*v^2/9540840 + 471918521393*v/18318412800 + 753220589/91592064
def marks5 (v : ℝ) : ℝ := (-169516944774372865191/22156126010621749194400)*v^0+(-1231354741146825635980191/35449801616994798711040000)*v^1+(23131464793146757153483/110780630053108745972000)*v^2+(40192066490546722531491/88624504042486996777600)*v^3+(-227427058937714511159/138475787566385932465)*v^4+(1)*v^5
def arm2 (v : ℝ) : ℝ := -posG0 v/posG1 v
private theorem residuals {v : ℝ} {d : Thirteen} (h0 : d 0=ix0 v)
 (hm : ∀ n∈lowerIndices, matchLower d v n) :
 posF0 v + posF1 v*(d 2) + posF2 v*(d 2)^2 =0 ∧ posG0 v+posG1 v*(d 2)=0 := by
 obtain ⟨h1,h7,h8,h3,h4,h5,h6⟩ := readNormalized h0 hm
 have E := hm 13 (by decide)
 have E' := hm 25 (by decide)
 unfold matchLower markTarget at E E'
 rw [arm_13] at E
 rw [arm_25] at E'
 norm_num [shared5,quintic,sextic] at E E'
 simp only [h0,h1,h7,h8,h3,h4,h5,h6] at E E'
 have hn := ne_of_gt (dd_pos v)
 constructor
 · linear_combination (norm := (dsimp [ix0,ix1,ix7,ix8,ix3,ix4,posF0,posF1,posF2];field_simp [hn];unfold dd;ring)) E
 · linear_combination (norm := (dsimp [ix0,ix1,ix7,ix8,ix3,ix4,ix5,ix6,posG0,posG1,slope5];field_simp [hn];unfold dd;ring)) E' - slope5*E
private theorem bezout (v : ℝ) :
 posG1 v*((-59719611489534619381324578806061421174791965300111013330569036560202810782804676835835008/23456059575003062749313126185792826690561835525665369977149662680520486697388733239672585)*v^0+(-8077724512640802448204706456514555547441108122050302806356771257763454818091880433688576/4691211915000612549862625237158565338112367105133073995429932536104097339477746647934517)*v^1+(375232351906501448683391250826888378035756316246936525073946696020843995783613392364718080/4691211915000612549862625237158565338112367105133073995429932536104097339477746647934517)*v^2+(-70156536297838297853419195900771777640520601782694935635365742788839691631941011341312000/426473810454601140896602294287142303464760645921188545039084776009463394497976967994047)*v^3+(37364682643326648508252633130664354230503385740076523054219464822127644610480910139392000/426473810454601140896602294287142303464760645921188545039084776009463394497976967994047)*v^4)+marks5 v*((-11005355728622977156482876772165832052309584013235864164142112855493945393630755205513762560/3838264294091410268069420648584280731182845813290696905351762984085170550481792711946423)*v^0+(3318452680711334606608518616370265909264068576862269794677655490487531546076165239486054400/1279421431363803422689806882861426910394281937763565635117254328028390183493930903982141)*v^1)=1 := by
 unfold posG1 marks5;ring
theorem mark_pivot {v : ℝ} (h : marks5 v=0) : posG1 v≠0 := by
 intro hz;have e := bezout v;rw [h,hz] at e;norm_num at e
private theorem determinant (v : ℝ) : posF0 v*(posG1 v)^2-posF1 v*posG0 v*posG1 v+posF2 v*(posG0 v)^2
 = (36862254650171935222183/31459148204175360000)*marks5 v := by unfold posF0 posF1 posF2 posG0 posG1 marks5;ring
theorem required_mark {v : ℝ} {d : Thirteen} (h0 : d 0=ix0 v)
 (hm : ∀ n∈lowerIndices, matchLower d v n) : marks5 v=0 ∧ d 2=arm2 v := by
 obtain ⟨e,l⟩ := residuals h0 hm
 have h := determinant v
 have hz : (36862254650171935222183/31459148204175360000:ℝ)*marks5 v=0 := by
  rw [←h]
  linear_combination (posG1 v)^2*e - (posF1 v*posG1 v-posF2 v*(posG0 v-posG1 v*d 2))*l
 have hp := (mul_eq_zero.mp hz).resolve_left (by norm_num)
 refine ⟨hp,?_⟩
 apply (eq_div_iff (mark_pivot hp)).mpr
 linarith [mul_comm (d 2) (posG1 v)]
theorem Incidence.five_position {z : Marks45.Chart} (h : Incidence z fiveTarget) {v : ℝ} (hv : root z v) :
 marks5 v=0 ∧ interpolate z v 2=arm2 v := by
 obtain ⟨hx,hm⟩ := h.five_lower hv
 have e : (unscaled (z.1 0) (interpolate z v)) 0=ix0 v := by rw [hx];dsimp [ix0];ring
 exact required_mark (d := unscaled (z.1 0) (interpolate z v)) e hm
#print axioms Incidence.five_position
end
end StructureCompetition.Physical45.Radial

