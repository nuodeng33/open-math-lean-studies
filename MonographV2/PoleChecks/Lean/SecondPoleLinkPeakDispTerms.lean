import SecondPoleLinkPeakDispFrame

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

omit [CharZero K] in
theorem disp_head0 (x H P Q M : K) (hm : M≠0) (h6 : v 6=1)
    (hx : v x<1) (hh : v (H/M)≤1) (hq : v (Q/M)≤1)
    (h : H*x^2=6*P+6*x*Q) : v (P/M)<1 := by
  have h₁ : v (x^2*(H/M))<1 := by
    rw [map_mul,map_pow,pow_two]
    exact (mul_le_of_le_one_right zero_le hh).trans_lt
      ((mul_le_of_le_one_right zero_le hx.le).trans_lt hx)
  have h₂ : v (6*x*(Q/M))<1 := by
    rw [map_mul,map_mul,h6,one_mul]
    exact (mul_le_of_le_one_right zero_le hq).trans_lt hx
  have he := v.map_sub_lt h₁ h₂
  rwa [show x^2*(H/M)-6*x*(Q/M)=6*(P/M) by
    field_simp
    linear_combination h,map_mul,h6,one_mul] at he

theorem disp_head1 (x H Q J a b f g A B : K)
    (ha0 : A≠0) (hb0 : B≠0) (hB : v B=1)
    (h2 : v 2=1) (h3 : v 3=1)
    (hx : v x<1) (hh : v (H/(A*B))≤1)
    (ha : v a≤v A) (hb : v (b/B+1)<1) (hf : v f≤v A) (hg : v g<1)
    (he : x*H=2*(Q+(3*(a*g+b*f)-J))) :
    v (Q/(A*B)-((J/B-5*f)/A+8*(f/A)))<1 := by
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha0)
  have h₁ : v (x*(H/(A*B))/2)<1 := by
    rw [map_div₀,h2,div_one,map_mul]
    exact (mul_le_of_le_one_right zero_le hh).trans_lt hx
  have h₂ : v ((a/A)*(g/B))<1 := by
    rw [map_mul,map_div₀,map_div₀,hB,div_one]
    exact (mul_le_of_le_one_left zero_le ((div_le_one₀ hp).mpr ha)).trans_lt hg
  have h₃ : v ((b/B+1)*(f/A))<1 := by
    rw [map_mul,map_div₀ v f]
    exact (mul_le_of_le_one_right zero_le ((div_le_one₀ hp).mpr hf)).trans_lt hb
  have h₄ := v.map_add_lt h₂ h₃
  rw [show Q/(A*B)-((J/B-5*f)/A+8*(f/A))=
      x*(H/(A*B))/2-3*((a/A)*(g/B)+(b/B+1)*(f/A)) by
    field_simp
    linear_combination -he]
  apply v.map_sub_lt h₁
  rwa [map_mul,h3,one_mul]

#print axioms disp_head0
#print axioms disp_head1
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 155000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftUpper1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftUpper2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftUpper3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftUpper4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftUpper5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftUpper6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftUpper7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftUpper8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftUpper9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

theorem disp_top_agree {E : Type} [Field E] [CharZero E] (x y : ℕ→E)
    (h0 : x 0=y 0) (h1 : x 1=y 1) (h2 : x 2=y 2) (h3 : x 3=y 3) (h10 : x 10=y 10) (h11 : x 11=y 11)
    (h12 : x 12=y 12) (h13 : x 13=y 13) (h14 : x 14=y 14) (h15 : x 15=y 15) (h16 : x 16=y 16)
    (h17 : x 17=y 17) (h18 : x 18=y 18) (h19 : x 19=y 19) (h24 : x 24=y 24) (h39 : x 39=y 39) :
    evalR 41 x biProjectedRow0=evalR 41 y biProjectedRow0 ∧
    evalR 41 x biProjectedRow1=evalR 41 y biProjectedRow1 := by
  constructor
  · apply (disp_top_eval0 x).trans
    refine Eq.trans ?_ (disp_top_eval0 y).symm
    simp only [dispTopEval0,h0,h1,h2,h3,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h24,h39]
  apply (disp_top_eval1 x).trans
  refine Eq.trans ?_ (disp_top_eval1 y).symm
  simp only [dispTopEval1,h0,h1,h10,h11,h12,h13,h14,h15,h16,h24]

#print axioms disp_top_agree

theorem disp_agree_at {E : Type} [Field E] [CharZero E] (y : Fin 31→E)
    (u v : Fin 10→E) (a : u 0=v 0) (b : u 1=v 1)
    (d : u 2=v 2) (f : u 3=v 3) (g : u 4=v 4) :
    let x := biChartAssignment y u 0 0
    let z := biChartAssignment y v 0 0
    evalR 41 x biProjectedRow0=evalR 41 z biProjectedRow0 ∧
    evalR 41 x biProjectedRow1=evalR 41 z biProjectedRow1 := by
  exact disp_top_agree (biChartAssignment y u 0 0) (biChartAssignment y v 0 0)
    (congrArg (fun c=>c-algebraMap ℚ E (3/8)*y 30) a)
    (congrArg (fun c=>c-algebraMap ℚ E (3/8)*y 29) b)
    f g rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d rfl

theorem disp_first_two {D E : Type} (Q : D→Prop) (r : D→E) (ev : RP→E)
    (a b c : D) (t u v : RP)
    (h : ∀ j : Fin 3, Q ((![a,b,c] : Fin 3→D) j) ∧
      r ((![a,b,c] : Fin 3→D) j)=ev ((![t,u,v] : Fin 3→RP) j)) :
    ev t=r a ∧ ev u=r b :=
  ⟨(h 0).2.symm,(h 1).2.symm⟩

#print axioms disp_agree_at
#print axioms disp_first_two

theorem disp_field_agree {D E : Type} [Field E] [CharZero E]
    (m : ℕ→D→E) (x y : RowInput D) (e t : D) (v : Fin 31→E)
    (a : x.a=y.a) (b : x.b=y.b) (d : x.d=y.d)
    (f : x.f=y.f) (g : x.g=y.g) :
    let u := fun j => m (finiteLowFieldColor j) (finiteLowFieldValues x e j)
    let w := fun j => m (finiteLowFieldColor j) (finiteLowFieldValues y t j)
    let p := biChartAssignment v u 0 0
    let q := biChartAssignment v w 0 0
    evalR 41 p biProjectedRow0=evalR 41 q biProjectedRow0 ∧
    evalR 41 p biProjectedRow1=evalR 41 q biProjectedRow1 := by
  exact disp_agree_at v
    (fun j => m (finiteLowFieldColor j) (finiteLowFieldValues x e j))
    (fun j => m (finiteLowFieldColor j) (finiteLowFieldValues y t j))
    (congrArg (m 10) a) (congrArg (m 9) b) (congrArg (m 8) d)
    (congrArg (m 6) f) (congrArg (m 5) g)

set_option maxHeartbeats 65000
theorem second_disp_top_coherence (q : SecondActualPrime) (A B : PencilSource) :
    let m := secondShiftChart q A B
    let l := secondDispChart q A B
    evalR 41 l biProjectedRow0=evalR 41 m biProjectedRow0 ∧
    evalR 41 l biProjectedRow1=evalR 41 m biProjectedRow1 := by
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  exact disp_field_agree (fun j z => r (dispCoord A B j z))
    secondDispInput secondShiftInput secondDispEta 0 (secondDispY q A B) rfl rfl rfl rfl rfl

#print axioms disp_field_agree
#print axioms second_disp_top_coherence

theorem second_shift_pair (q : SecondActualPrime) (A B : PencilSource)
    (h : DispBounds q A B) :
    let i := primeToField (secondIdeal q)
    let m := secondShiftChart q A B
    evalR 41 m biProjectedRow0=takeResidue i (secondFiniteActualH0.snd/(A*B)) ∧
    evalR 41 m biProjectedRow1=takeResidue i (secondFiniteActualH1.snd/(A*B)) := by
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  let m := secondShiftChart q A B
  exact disp_first_two
    (fun z : DualNumber PencilSource=> secondV q (z.snd/(A*B))≤1)
    (fun z=>r (z.snd/(A*B))) (evalR 41 m)
    secondFiniteActualH0 secondFiniteActualH1 secondFiniteActualH
    biProjectedRow0 biProjectedRow1 biProjectedRow2
    (second_shift_high_project q A B h.ha0 h.hb0 h.small h.param h.big h.a h.b h.d h.f h.g)

#print axioms second_shift_pair

theorem disp_chain_top {E : Type} [Field E] [CharZero E]
    (x l m : ℕ→E) (a b : E) (raw : ∀ p, evalR 41 l p=dispValue x p)
    (bridge : evalR 41 l biProjectedRow0=evalR 41 m biProjectedRow0 ∧
      evalR 41 l biProjectedRow1=evalR 41 m biProjectedRow1)
    (endRows : evalR 41 m biProjectedRow0=a ∧ evalR 41 m biProjectedRow1=b) :
    dispValue x biProjectedRow0=a ∧ dispValue x biProjectedRow1=b :=
  ⟨(raw _).symm.trans (bridge.1.trans endRows.1),(raw _).symm.trans (bridge.2.trans endRows.2)⟩

#print axioms disp_chain_top

theorem SecondShiftBand.high_values {q : SecondActualPrime} (w : SecondShiftBand q) :
    let i := primeToField (secondIdeal q)
    let x := secondDispArgs q
    let m := secondDispScale*ratio29
    dispValue x biProjectedRow0=takeResidue i (secondFiniteActualH0.snd/m) ∧
    dispValue x biProjectedRow1=takeResidue i (secondFiniteActualH1.snd/m) := by
  exact disp_chain_top (secondDispArgs q)
    (secondDispChart q secondDispScale ratio29) (secondShiftChart q secondDispScale ratio29)
    _ _ w.match_values (second_disp_top_coherence q secondDispScale ratio29)
    (second_shift_pair q secondDispScale ratio29 w.bounds)

#print axioms SecondShiftBand.high_values

set_option maxHeartbeats 155000
theorem SecondShiftBand.high_actual {q : SecondActualPrime} (w : SecondShiftBand q) :
    let i := primeToField (secondIdeal q)
    let r := takeResidue i
    let m := secondDispScale*ratio29
    let z := secondOriginalEvenRow
    r (secondFiniteActualH0.snd/m)=0 ∧
    r (secondFiniteActualH1.snd/m)=dispJ (secondShiftLabels q) (r z.t)+3*r (z.f/secondDispScale) := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let V := secondV q
  let A := secondDispScale
  let B := ratio29
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  let y := secondShiftLabels q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ b, i b=x) ↔ V x≤1 := second_scalar_local_iff q
  have h := w.bounds
  have hp := second_shift_high_project q A B h.ha0 h.hb0 h.small h.param h.big h.a h.b h.d h.f h.g
  have hq : V (secondFiniteActualH1.snd/(A*B))≤1 := (hp 1).1
  have hh : V (secondFiniteActualH.snd/(A*B))≤1 := (hp 2).1
  have hb : V B=1 := ratio29_unit q
  have h8 : V (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  obtain ⟨_,_,_,_,_,_,hx,_⟩ := second_shift_outer_frame q w.good w.odd w.a w.d w.f w.s
  have hx' : V z.x<1 := by
    rw [map_mul] at hx
    have hs : 1<V z.s := (le_max_left _ _).trans_lt w.s
    exact (le_mul_of_one_le_right zero_le hs.le).trans_lt
      (hx.trans_lt (h.f.trans_lt h.small))
  have ha : V actualSecondShiftedA≤V A := by
    have hu : V (algebraMap ℚ PencilSource (3/8))≤1 := by
      rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
      exact secondAdic_base_le_one q _
    apply V.map_sub_le h.a
    rw [map_mul,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact (mul_le_of_le_one_left zero_le hu).trans h.param
  obtain ⟨_,_,_,hβ,_,_,_,_,_,hg,_⟩ := second_shift_scales q w.good w.a w.d w.f w.s
  rw [shiftb_physical] at hβ
  have hq' := disp_head1 V z.x secondFiniteActualH.snd secondFiniteActualH1.snd shiftJ
    actualSecondShiftedA secondFiniteShiftedB z.f u.g A B h.ha0 h.hb0 hb
    (secondAdic_nat_unit q 2 (by decide)) (secondAdic_nat_unit q 3 (by decide))
    hx' hh ha hβ h.f hg second_shift_error
  constructor
  · exact take_small V i hi hv _ (disp_head0 V z.x secondFiniteActualH.snd secondFiniteActualH0.snd
      secondFiniteActualH1.snd _ (mul_ne_zero h.ha0 h.hb0) (secondAdic_nat_unit q 6 (by decide))
      hx' hh hq secondFiniteActual_high_zero)
  let j := shiftJ/B-5*z.f
  obtain ⟨hf,hf',hj,hj'⟩ := second_shift_finite_heads q w.good w.a w.d w.f w.s w.t
  have hA (b : PencilSource) : b/A=z.s*b := by change b/z.s⁻¹=_;rw [div_inv_eq_mul,mul_comm]
  rw [hA (shiftJ/B-5*z.f),hA z.f] at hq'
  have h8' : V (8*(z.s*z.f))≤1 := by rw [map_mul,h8,one_mul];exact hf
  have hh' := take_gap V i hi hv (V.map_add_le hj h8') hq'
  rw [take_add V i hi hv _ _ hj h8',take_mul V i hi hv _ _ h8.le hf,
    show takeResidue i 8=8 from take_natural i hi 8] at hh'
  change r (secondFiniteActualH1.snd/(A*B))=dispJ y (r z.t)+3*r (z.f/A)
  change r (secondFiniteActualH1.snd/(A*B))=r (z.s*j)+8*r (z.s*z.f) at hh'
  change r (z.s*j)=dispJ y (r z.t)-5*dispF y (r z.t) at hj'
  change r (z.s*z.f)=dispF y (r z.t) at hf'
  rw [hh',hA z.f,hj',hf']
  ring

#print axioms SecondShiftBand.high_actual

theorem SecondShiftBand.high_terms {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    dispValue x biProjectedRow0=0 ∧
      dispValue x biProjectedRow1=dispJ (secondShiftLabels q) (x 5)+3*x 2 := by
  have a := w.high_actual
  have b := w.high_values
  exact ⟨b.1.trans a.1,b.2.trans a.2⟩

#print axioms SecondShiftBand.high_terms

end
end MultiplicationBudget.BReflection.Semilinear
