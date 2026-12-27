import SecondPoleLinkPeakJetCore
import FirstPeakSixStrip
import SecondFiniteHighTriple
import SecondFiniteActualHighRow
import SecondFinitePoleValuation
import SecondPoleLinkShiftGrade
import SecondFiniteValuationGrade
import SecondOriginalXSection
import SecondPoleLinkLowSlots
import SecondPoleLinkShiftSeven
import SecondOriginalGap

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakPrefix (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

def peakHead {R : Type} [Zero R] (w : RowInput R) : RowInput R :=
  ⟨w.a,w.b,w.d,w.f,w.g,0,0,0,0,0,0⟩

def peakHeadResidue (A : ValuationSubring K) (w : RowInput (DualNumber K)) :
    RowInput (ResidueField A) :=
  ⟨red A w.a.fst,red A w.b.snd,red A w.d.fst,red A w.f.fst,red A w.g.snd,0,0,0,0,0,0⟩

omit [CharZero K] in
theorem peak_component (A : ValuationSubring K) (z : DualNumber K)
    (a : A.valuation z.fst≤1) (b : A.valuation z.snd≤1) :
    ∃ u : DualNumber A, finiteDualScaleMap A.subtype 1 u=z ∧
      finiteDualScaleMap (IsLocalRing.residue A) 1 u=⟨red A z.fst,red A z.snd⟩ := by
  let x := liftTo A _ a
  let y := liftTo A _ b
  refine ⟨⟨x,y⟩,TrivSqZeroExt.ext rfl (one_mul _),TrivSqZeroExt.ext (red_of x).symm ?_⟩
  exact (one_mul _).trans (red_of y).symm

theorem PeakData.prefix_lift (h : PeakData A.valuation y w) (ha : A.valuation w.a.fst<1) :
    let φ := finiteDualScaleMap A.subtype 1
    let ψ := finiteDualScaleMap (IsLocalRing.residue A) 1
    ∃ (u : Fin 31→DualNumber A) (r : RowInput (DualNumber A)),
      φ ∘ u=y ∧ mapRowInput φ r=peakHead w ∧
      NormalB.target (ψ ∘ u)=chartTarget (red A (y 29).snd) ∧
      mapRowInput ψ r=chartInput (peakHeadResidue A w) := by
  let F := ResidueField A
  let φ := finiteDualScaleMap A.subtype 1
  let ψ := finiteDualScaleMap (IsLocalRing.residue A) 1
  have zero : A.valuation 0≤1 := by rw [map_zero];exact zero_le
  have all (j : Fin 31) : A.valuation (y j).snd≤1 := by
    by_cases e : j=29
    · subst j
      exact h.second
    exact (h.rest j e).le
  choose u hu hz using fun i=>peak_component A (y i) (h.first i).le (all i)
  obtain ⟨oa,ob,od,of',og,_⟩ := h.pure
  obtain ⟨a,ea,ra⟩ := peak_component A w.a h.a (by rw [oa];exact zero)
  obtain ⟨b,eb,rb⟩ := peak_component A w.b (by rw [ob];exact zero) h.b
  obtain ⟨d,ed,rd⟩ := peak_component A w.d h.d (by rw [od];exact zero)
  obtain ⟨f,ef,rf⟩ := peak_component A w.f h.f (by rw [of'];exact zero)
  obtain ⟨g,eg,rg⟩ := peak_component A w.g (by rw [og];exact zero) h.g
  let r : RowInput (DualNumber A) := ⟨a,b,d,f,g,0,0,0,0,0,0⟩
  have odd (x : F) : (⟨0,x⟩:DualNumber F)=line F*embed F x := by
    apply TrivSqZeroExt.ext
    · exact (zero_mul _).symm
    change x=0*0+1*x
    rw [zero_mul,zero_add,one_mul]
  refine ⟨u,r,funext hu,?_,?_,?_⟩
  · simp only [r,mapRowInput,ea,eb,ed,ef,eg,map_zero,peakHead]
  · have q : ψ ∘ u=Direction.labels (single (embed F (red A (y 29).snd))) (line F) := by
      funext i
      rw [Function.comp_apply,show ψ (u i)=_ from hz i,(red_vanish (h.first i).le).mpr (h.first i)]
      by_cases e : i=29
      · subst i
        exact odd _
      have ne : i.val≠29 := fun eq=>e (Fin.ext eq)
      rw [(red_vanish (all i)).mpr (h.rest i e),Direction.labels,single,ite_eq_right ne]
      split
      · rfl
      rw [mul_zero]
      rfl
    rw [q,square_label]
    rfl
  dsimp only [r,mapRowInput]
  rw [ra,rb,rd,rf,rg,oa,ob,od,of',og,red_zero,(red_vanish h.a).mpr ha,
    odd (red A w.b.snd),odd (red A w.g.snd)]
  simp only [map_zero,chartInput,peakHeadResidue,embed,mul_zero]
  rfl

#print axioms peakHead
#print axioms peakHeadResidue
#print axioms peak_component
#print axioms PeakData.prefix_lift
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakPrefixLead (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem peak_head_invariant {R : Type} [CommRing R] [Algebra ℚ R]
    (Y : R[X]) (z : RowInput R) :
    finiteHighTriple Y (peakHead z)=finiteHighTriple Y z := by
  have e : sectionT Y {peakHead z with x:=0}=sectionT Y {z with x:=0} := by
    simp only [sectionT,T5,T4,T3,T2,T1,T0,peakHead]
  simp only [finiteHighTriple,e]
  rfl

theorem peak_chart_high (u : K) (z : RowInput K) :
    let H := finiteHighTriple (chartTarget u) (chartInput z)
    (H 1).snd=0 ∧ (H 2).snd=0 ∧ (z.g=0 → (H 0).snd=0) := by
  let Y := chartTarget u
  let w := chartInput z
  let T := sectionT Y w
  have he := Direction.lead u z 0
  change (trial Y w (line K*embed K 0)).H=0 ∧
    2*(trial Y w (line K*embed K 0)).J= -(line K*embed K 0) ∧
    3*(trial Y w (line K*embed K 0)).N= -2*embed K z.f*(line K*embed K z.g) at he
  rw [map_zero,mul_zero,neg_zero,trial,prefix_zero _ w rfl] at he
  have twice (x : DualNumber K) (h : 2*x=0) : x.snd=0 := by
    have a := congrArg TrivSqZeroExt.snd h
    change 2*x.snd+0*x.fst=0 at a
    linear_combination a/2
  refine ⟨twice _ he.2.1,?_,?_⟩
  · change (3*hOf Y T).snd=0
    have q : hOf Y T=0 := he.1
    rw [q,mul_zero]
    rfl
  intro g
  have n := he.2.2
  rw [g,map_zero,mul_zero,mul_zero] at n
  change 3*((vOf Y T).coeff 4*0-(pOf Y T).coeff 7)=0 at n
  rw [mul_zero,zero_sub] at n
  have h := congrArg TrivSqZeroExt.snd n
  change 3*(-(pOf Y T).coeff 7).snd+0*(-(pOf Y T).coeff 7).fst=0 at h
  rw [TrivSqZeroExt.snd_neg] at h
  change ((pOf Y T).coeff 7).snd=0
  linear_combination -h/3

theorem PeakData.prefix_read [Algebra ℚ A] [CharZero (ResidueField A)]
    (h : PeakData A.valuation y w) (ha : A.valuation w.a.fst<1) (i : Fin 3) :
    reads A (finiteHighTriple (NormalB.target y) w i).snd
      (finiteHighTriple (chartTarget (red A (y 29).snd)) (chartInput (peakHeadResidue A w)) i).snd := by
  let φ := finiteDualScaleMap A.subtype 1
  let ψ := finiteDualScaleMap (IsLocalRing.residue A) 1
  obtain ⟨u,r,h1,h2,h3,h4⟩ := h.prefix_lift ha
  let z := finiteHighTriple (NormalB.target u) r i
  have s := finiteHighTriple_map φ (NormalB.target_top u) r i
  have t := finiteHighTriple_map ψ (NormalB.target_top u) r i
  unfold φ at s
  unfold ψ at t
  rw [NormalB.target_map,h1,h2,peak_head_invariant] at s
  rw [NormalB.target_map,h3,h4] at t
  rw [←s,←t]
  change reads A (1*A.subtype z.snd) (1*IsLocalRing.residue A z.snd)
  rw [one_mul,one_mul]
  exact read_scalar _

theorem PeakData.prefix_limits [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1) :
    let H := finiteHighTriple (NormalB.target y) w
    A.valuation (H 0).snd≤1 ∧ A.valuation (H 1).snd<1 ∧ A.valuation (H 2).snd<1 ∧
      (A.valuation w.g.snd<1 → A.valuation (H 0).snd<1) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  have j := h.prefix_read ha
  have e := peak_chart_high (red A (y 29).snd) (peakHeadResidue A w)
  exact ⟨(j 0).1,(red_vanish (j 1).1).mp ((j 1).2.trans e.1),
    (red_vanish (j 2).1).mp ((j 2).2.trans e.2.1),fun k=>
      (red_vanish (j 0).1).mp ((j 0).2.trans (e.2.2 ((red_vanish h.g).mpr k)))⟩

#print axioms peak_head_invariant
#print axioms peak_chart_high
#print axioms PeakData.prefix_read
#print axioms PeakData.prefix_limits
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakSlope (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.prefix_identity (h : PeakData A.valuation y w) :
    let H := finiteHighTriple (NormalB.target y) w
    (H 2).snd*w.x.fst^2=6*(H 0).snd+6*w.x.fst*(H 1).snd ∧
    3*peakParam y w=w.x.fst*(H 2).snd := by
  let Y := NormalB.target y
  let z : RowInput (DualNumber K) := {w with x:=0}
  let H := finiteHighTriple Y w
  have hy : Centered Y 32 := NormalB.target_top y
  have a : H 2=120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+
      16*Y.coeff 30*Y.coeff 29+Y.coeff 27 := (actual_second_H_constant hy z).2.2.2.2
  have hx := h.pure.2.2.2.2.2.1
  constructor
  · have e := (actual_second_high_quadratic hy w).1
    have k : (secS Y w).coeff 7=0 := congrFun h.solve 0
    rw [k,mul_zero,←a] at e
    exact second_finite_dual_E0 w.x (H 2) (H 0) (H 1) hx e.symm
  have b : H 2=3*hOf Y (sectionT Y w) := a.trans (actual_second_H_constant hy w).2.2.2.2.symm
  change 3*(w.x.fst*(hOf Y (sectionT Y w)).snd+w.x.snd*(hOf Y (sectionT Y w)).fst)=
    w.x.fst*(H 2).snd
  rw [b,hx]
  change 3*(_+0*_)=w.x.fst*(3*(hOf Y (sectionT Y w)).snd+0*(hOf Y (sectionT Y w)).fst)
  ring

omit [CharZero K] in
theorem peak_prefix_scalar {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (x H b j : K) (q : v 6≤1)
    (hh : v H<1) (hb : v b≤1) (hj : v j<1) (e : H*x^2=6*b+6*x*j) :
    v (x*H)<1 := by
  rcases le_or_gt (v x) 1 with hx|hx
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt hh
  have a := (second_finite_pole_eta v x H b j 1 one_ne_zero hx q
    (by rwa [div_one]) (by rw [div_one];exact hj.le) e).2.2
  rw [div_one,div_one] at a
  have b' : v (6*j)<1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le q).trans_lt hj
  simpa only [sub_add_cancel] using v.map_add_lt a b'

theorem PeakData.entry_small [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1) :
    A.valuation (peakParam y w)<1 := by
  have h6 : A.valuation 6=1 := by simpa using hc.integer_unit 6 (by decide)
  have h3 : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have e := h.prefix_identity
  have u := h.prefix_limits hc ha
  have t := peak_prefix_scalar A.valuation _ _ _ _ h6.le u.2.2.1 u.1 u.2.1 e.1
  rw [←e.2,map_mul,h3,one_mul] at t
  exact t

#print axioms PeakData.prefix_identity
#print axioms peak_prefix_scalar
#print axioms PeakData.entry_small
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakGrade (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.target_grade (h : PeakData A.valuation y w) :
    (secondFiniteValGrade A.valuation 1 1 le_rfl).Good (NormalB.target y) := by
  let g := secondFiniteValGrade A.valuation 1 1 le_rfl
  let Y := NormalB.target y
  have hy : Centered Y 32 := NormalB.target_top _
  have odd (i : Fin 31) : A.valuation (y i).snd≤1 := by
    by_cases a : i=29
    · subst i
      exact h.second
    exact (h.rest i a).le
  intro j
  change g.pure j (Y.coeff j)
  by_cases hj : j<31
  · let k : Fin 31 := ⟨j,hj⟩
    rw [show Y.coeff j=y k from peak_target_coeff y k]
    change finiteValColor A.valuation 1 1 j (y k)
    have b := h.labels k
    rcases (show j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 by omega) with hm|hm|hm|hm
    · rw [ite_eq_left (show k.val%2=0 by dsimp [k];omega)] at b
      simp only [finiteValColor,hm]
      exact ⟨b,(h.first k).le⟩
    · rw [ite_eq_right (show k.val%2≠0 by dsimp [k];omega)] at b
      simp only [finiteValColor,hm]
      exact ⟨b,odd k⟩
    · rw [ite_eq_left (show k.val%2=0 by dsimp [k];omega)] at b
      simp only [finiteValColor,hm]
      exact ⟨b,(h.first k).le⟩
    rw [ite_eq_right (show k.val%2≠0 by dsimp [k];omega)] at b
    simp only [finiteValColor,hm,one_mul]
    exact ⟨b,odd k⟩
  by_cases e : j=31
  · subst j
    rw [show Y.coeff 31=0 from hy.prev (by decide)]
    exact g.zero _
  by_cases e' : j=32
  · subst j
    rw [hy.top]
    exact g.period (by decide) g.one
  rw [coeff_eq_zero_of_natDegree_lt (by rw [hy.degree];omega)]
  exact g.zero _

theorem PeakData.prefix_grade [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1) :
    let g := secondFiniteValGrade A.valuation 1 1 le_rfl
    let Y := NormalB.target y
    let T := sectionT Y w
    g.Good T ∧ g.Good (Y%ₘT) ∧ g.Good (vOf Y T) ∧ g.Good (pOf Y T) ∧
      g.Good (wOf Y T) ∧ g.Good (lOf Y T) := by
  let v := A.valuation
  let g := secondFiniteValGrade v 1 1 le_rfl
  let Y := NormalB.target y
  let z : RowInput (DualNumber K) := {w with x:=0}
  let T := sectionT Y z
  have hy : Centered Y 32 := NormalB.target_top _
  have hY : g.Good Y := h.target_grade
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber K) r) :=
    ⟨rfl,(Model.rat_grade (u:=1) hc r).1⟩
  obtain ⟨a,b,d,f,l,_⟩ := h.pure
  have hT : g.Good T := finite_high_section_zero_good g hrat hy hY z
    ⟨a,h.a⟩ ⟨b,h.b⟩ ⟨d,h.d⟩ ⟨f,h.f⟩ ⟨l,h.g⟩ rfl
  have he : g.pure 3 (w.x*hOf Y T) := by
    have eh : hOf Y T=hOf Y (sectionT Y w) := by
      unfold T
      rw [section_h hy,section_h hy]
      rfl
    rw [eh]
    exact ⟨h.entry_zero,(h.entry_small hc ha).le.trans (one_mul _).ge⟩
  have ht : g.Good (sectionT Y w) := by
    rw [actual_original_x_section hy w]
    exact g.good_sub hT (g.mono (g.mul (hrat (1/2)) he))
  have t := section_center Y w
  exact ⟨ht,(g.good_div_mod Y _ hY ht t.monic (by rw [t.degree])).2,
    finite_high_graded_div g hy t hY ht⟩

def peakShift (Y : (DualNumber K)[X]) (w : RowInput (DualNumber K)) :=
  let T := sectionT Y w
  shiftForm T (vOf Y T) (wOf Y T) (pOf Y T) (lOf Y T) (Y%ₘT)

theorem PeakData.shift_grade [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1)
    (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    (peakShift (NormalB.target y) w j).good (secondFiniteValGrade A.valuation 1 1 le_rfl) j := by
  obtain ⟨ht,ho,hv,hp,hw,hl⟩ := h.prefix_grade hc ha
  exact shift_form_good _ ht hv hw hp hl ho j hj

#print axioms PeakData.target_grade
#print axioms PeakData.prefix_grade
#print axioms peakShift
#print axioms PeakData.shift_grade
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakSlot (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem peak_low_vanish {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    {Y : R[X]} (hy : Centered Y 32) {w : RowInput R} (h : rows Y w=0)
    (j : ℕ) (hj : j=9 ∨ j=10 ∨ j=11) : (secR Y w).coeff j=0 := by
  have k : (secRsub Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl
    · exact congrFun h (6:Fin 11)
    · exact congrFun h (5:Fin 11)
    exact congrFun h (4:Fin 11)
  rw [secRsub,coeff_sub,coeff_C_mul,coeff_eq_zero_above (secC_center hy w).degree.le
    (by omega : 8<j),mul_zero,sub_zero] at k
  exact k

theorem PeakData.raw_form (data : PeakData A.valuation y w) (j : ℕ) (hj : j=5 ∨ j=6 ∨ j=7) :
    let Y := NormalB.target y
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let F := shiftForm T V W P L (Y%ₘT) j
    F.row w.t w.c w.s w.r (L.coeff j) (if j=6 then w.s else if j=5 then w.r else 0)=0 := by
  let Y := NormalB.target y
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  have hr : w.r.fst=0 := data.pure.2.2.2.2.2.2.2.2.2.2
  have hr' : w.r^2=0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change w.r.fst*w.r.fst=0
      rw [hr,mul_zero]
    change w.r.fst*w.r.snd+w.r.snd*w.r.fst=0
    rw [hr,zero_mul,mul_zero,zero_add]
  have hz : cut V (Y%ₘdFactor T W w.t w.c w.s w.r) j=0 := by
    have h : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl|rfl
      · exact congrFun data.solve (9:Fin 11)
      · exact congrFun data.solve (8:Fin 11)
      exact congrFun data.solve (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at h
    exact h
  have h := shift_form_identity hy hT.cent hT.L7 hT.P10 h9 w.t w.c w.s w.r hr' j hj
  have h10 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 10=0 :=
    peak_low_vanish hy data.solve 10 (Or.inr (Or.inl rfl))
  have h9' : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    peak_low_vanish hy data.solve 9 (Or.inl rfl)
  dsimp only at h
  rw [hz,h9',h10,mul_zero,mul_zero,sub_zero,sub_zero] at h
  exact h

#print axioms PeakData.raw_form

variable [Algebra PencilField K] (model : PeakData A.valuation y w)
    (center : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1)
include model center ha

theorem PeakData.slots :
    let v := A.valuation
    let Y := NormalB.target y
    let T := sectionT Y w
    let H₀ := finiteHighTriple Y w 0
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let e := P.coeff 11
    let H := V.coeff 6*e
    let K' := P.coeff 7-e*T.coeff 8
    let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
    v (O.coeff 11).snd≤1 ∧ v (W.coeff 2).fst≤1 ∧
      v (O.coeff 9).snd≤1 ∧ v L.snd≤1 ∧ v K'.snd≤1 ∧
      v H.snd≤1 ∧ v (P.coeff 8).fst≤1 ∧ v (V.coeff 6).fst≤1 ∧
      0=(O.coeff 11).snd-w.t.fst*H₀.snd+
        w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd ∧
      2*w.c.fst*w.r.snd-w.t.fst^2*w.g.snd=w.c.fst*H.snd-(O.coeff 9).snd-w.t.fst*L.snd+w.s.fst*K'.snd+
        w.s.fst^2*(W.coeff 1).snd+w.r.snd*((P.coeff 8).fst-2*(V.coeff 6).fst*w.s.fst) := by
  let v := A.valuation
  let Y := NormalB.target y
  let H₀ := finiteHighTriple Y w 0
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let O := Y%ₘT
  let e := P.coeff 11
  have hy : Centered Y 32 := NormalB.target_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨h,_,h₆,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h9 w.t w.c w.s w.r
  change (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=O.coeff 11-
    w.t*(P.coeff 7-e*V.coeff 4)+w.s*e*W.coeff 2-w.c*e+2*w.s*w.r at h
  have h11 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=0 :=
    peak_low_vanish hy model.solve 11 (Or.inr (Or.inr rfl))
  have h7 : P.coeff 7-e*V.coeff 4=H₀ := by
    obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
    change hOf Y T=hOf Y Z at hh
    change V=vOf Y Z at hv
    change P.coeff 7=H₀+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    have he : e=w.x*hOf Y T := ht.P11
    rw [h7,he,hh,hv,add_sub_cancel_right]
  rw [h11,h7] at h
  obtain ⟨hTg,hO,hV,hP,hW,_⟩ := model.prefix_grade center ha
  have he0 : e.fst=0 := (hP 11).1
  have hW' : v (W.coeff 2).fst≤1 := (hW 2).2
  obtain ⟨_,_,_,_,_,_,ht',_,hc,hs,_⟩ := model.pure
  let g := secondFiniteValGrade v 1 1 le_rfl
  let H := V.coeff 6*e
  let K' := P.coeff 7-e*T.coeff 8
  let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
  have hH : g.pure 1 H := g.period (by decide) (g.mul (hV 6) (hP 11))
  have hK : g.pure 3 K' := by
    have hK' : g.pure 7 (e*T.coeff 8) := g.period (by decide) (g.mul (hP 11) (hTg 8))
    unfold K'
    rw [sub_eq_add_neg]
    exact g.period (by decide) (g.add (hP 7) (g.neg hK'))
  have hL : g.pure 1 L := by
    have ht₀ : g.pure 6 (W.coeff 0*V.coeff 6) := g.mul (hW 0) (hV 6)
    have ht₁ : g.pure 6 (T.coeff 9*V.coeff 5) := g.period (by decide) (g.mul (hTg 9) (hV 5))
    have ht₂ : g.pure 1 (e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) := by
      simp only [sub_eq_add_neg]
      exact g.period (by decide) (g.mul (hP 11) (g.add (g.add (hTg 6) (g.neg ht₀)) (g.neg ht₁)))
    have hv : g.pure 5 (V.coeff 5*P.coeff 8) := g.period (by decide) (g.mul (hV 5) (hP 8))
    have hw : g.pure 5 (W.coeff 2*P.coeff 7) := g.period (by decide) (g.mul (hW 2) (hP 7))
    unfold L
    refine g.add ?_ ht₂
    simp only [sub_eq_add_neg]
    exact g.period (by decide) (g.add (g.add hv (g.neg (hP 5))) (g.neg hw))
  have h₆' : 2*w.c.fst*w.r.snd-w.t.fst^2*w.g.snd=w.c.fst*H.snd-
      (O.coeff 9).snd-w.t.fst*L.snd+w.s.fst*K'.snd+w.s.fst^2*(W.coeff 1).snd+
      w.r.snd*((P.coeff 8).fst-2*(V.coeff 6).fst*w.s.fst) := by
    have h₉ : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 := peak_low_vanish hy model.solve 9 (Or.inl rfl)
    rw [h₉,ht.L5] at h₆
    change 0=O.coeff 9-w.t^2*w.g+w.c*(2*w.r-H)-W.coeff 1*w.s^2+
      2*V.coeff 6*w.s*w.r-w.s*K'-w.r*P.coeff 8+w.t*L+w.r*e*T.coeff 9 at h₆
    have hr : w.r.fst=0 := model.pure.2.2.2.2.2.2.2.2.2.2
    have h' := congrArg TrivSqZeroExt.snd h₆
    simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
      show ∀ u v : DualNumber K, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
      show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
      show (2:DualNumber K).fst=(2:K) from rfl,
      show (2:DualNumber K).snd=0 from rfl,
      hr,hs,hc,ht',he0] at h'
    linear_combination -h'
  refine ⟨?_,hW',(hO 9).2,hL.2,?_,hH.2,(hP 8).2,(hV 6).2,?_,h₆'⟩
  · simpa only [one_mul] using (show v (O.coeff 11).snd≤1*1 from (hO 11).2)
  · simpa only [one_mul] using (show v K'.snd≤1*1 from hK.2)
  change w.t.snd=0 at ht'
  change w.s.snd=0 at hs
  change w.c.snd=0 at hc
  have h' := congrArg TrivSqZeroExt.snd h
  change 0=(O.coeff 11).snd-w.t.fst*H₀.snd+
    w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ u v : DualNumber K, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,
    show (2:DualNumber K).snd=0 from rfl,he0,ht',hs,hc] at h'
  linear_combination h'

#print axioms peak_low_vanish
#print axioms PeakData.slots
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
