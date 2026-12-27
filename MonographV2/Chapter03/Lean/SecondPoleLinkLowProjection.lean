import SecondPoleLinkAcquire
import SecondPoleLinkPairInputs
import SecondPoleLinkFourSix
import SecondPoleLinkFifth
import SecondPoleLinkScaling
import SecondPoleLinkSevenInputs
import SecondPoleLinkTenInputs
/-! Arithmetic in the genuine adic residue of one second-pencil prime. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole




private theorem valuation_mul_max {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    x*max y z=max (x*y) (x*z) := by
  rcases le_total y z with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
  rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]

theorem second_choose_high (q : SecondActualPrime) (x y z : PencilSource) :
    ∃ A, secondV q A=max (max (secondV q x) (secondV q y)) (secondV q z) := by
  let V := secondV q
  obtain ⟨a,ha⟩ : ∃ a, V a=max (V x) (V y) := by
    rcases le_total (V x) (V y) with h|h
    · exact ⟨y,(max_eq_right h).symm⟩
    exact ⟨x,(max_eq_left h).symm⟩
  rcases le_total (V a) (V z) with h|h
  · exact ⟨z,(max_eq_right (ha.ge.trans h)).symm⟩
  exact ⟨a,ha.trans (max_eq_left (h.trans ha.le)).symm⟩

theorem second_fifth_tight (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let D := max (max (V z.a) (V z.f)) (V trueParam)
    let σ := z.c/z.t^2
    V (σ*z.s) ≤ D ∧ V (2*σ*z.s-z.f) < D := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  obtain ⟨x,y,e,w,hx,hy,he,hw,hr⟩ := second_fifth_bound_coeff q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
  have h := fifth_tight V z.s z.t z.c z.f x y e w A (secondAdic_nat_unit q 2 (by decide))
    ha0 hA' ht hc hs h₄ hx hy he hw hr
  change V A=_ at hA
  rw [hA] at h
  exact h

/-- One actual initial equation in the intermediate range and strict
smallness of its first direction scale. -/
theorem second_fifth_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    secondV q d.A<1 ∧
      secondV q d.μ*max (max (secondV q secondOriginalEvenRow.a)
        (secondV q secondOriginalEvenRow.f)) (secondV q trueParam) ≤ secondV q d.A ∧
      -ρ (d.w 1)+2*ρ (d.w 2)=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  obtain ⟨h₁,h₂⟩ := second_fifth_tight q ha hd hf ht hc hs
  obtain ⟨hm,hμ,hA,_,_,_,hw,_,_,_,hL,_,hsmall,_⟩ := he
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have bound (j : Fin 4) : V (secondMidFirst d.μ j) ≤ V d.A := by
    have h := (hv _).mp ⟨d.w j,rfl⟩
    rwa [hw,map_div₀,div_le_one₀ hp] at h
  have ha' : V actualSecondShiftedA ≤ V d.A := bound 0
  have hf' : V (d.μ*z.f) ≤ V d.A := bound 1
  have hrat : V (algebraMap ℚ PencilSource (3/8))≤1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h30 : V (secondOriginalTargetLabels 30)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h30' : V (d.μ*(algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30))≤V d.A := by
    rw [map_mul,map_mul,h30]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le hrat) zero_le).trans hL
  have hα : V (d.μ*actualSecondShiftedA)≤V d.A := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hμ.le).trans ha'
  have ha₁ := V.map_add_le hα h30'
  unfold actualSecondShiftedA at ha₁
  rw [←mul_add,sub_add_cancel,map_mul] at ha₁
  rw [map_mul] at hf'
  have hmax : V d.μ*max (max (V z.a) (V z.f)) (V trueParam)≤V d.A := by
    rw [valuation_mul_max,valuation_mul_max]
    exact max_le (max_le ha₁ hf') hL
  have hl := (mul_lt_mul_of_pos_left h₂
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm))).trans_le hmax
  refine ⟨hsmall hf (h₁.trans (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)),hmax,?_⟩
  have hf₀ : i (d.w 1)=d.μ*z.f/d.A := hw 1
  have hs₀ : i (d.w 2)=d.μ*σ*z.s/d.A := hw 2
  have hstrict : V (i (-(d.w 1)+2*d.w 2))<1 := by
    rw [map_add,map_neg,map_mul,map_ofNat,hf₀,hs₀,
      show -(d.μ*z.f/d.A)+2*(d.μ*σ*z.s/d.A)=d.μ*(2*σ*z.s-z.f)/d.A by ring,
      map_div₀,map_mul]
    exact (div_lt_one₀ hp).mpr hl
  have hres := strict_zero V i (primeToField_injective (secondIdeal q)) hv _ hstrict
  rw [map_add,map_neg,map_mul,map_ofNat] at hres
  exact hres


theorem second_sixth_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let E := max (max (V u.b) (V u.g)) 1
    V (z.c/z.t^2*u.r)≤E ∧ V d.μ*E≤V d.B ∧ -ρ (d.y 1)+2*ρ (d.y 2)=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  have htp := zero_lt_one.trans ht
  have hs₁ : V z.s < V z.t := by
    have h₀ := (second_fifth_tight q ha hd hf ht hc hs).1
    have h₁ : V (z.c/z.t^2*z.s)≤1 :=
      h₀.trans (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
    rw [show z.c/z.t^2*z.s=z.c*z.s/z.t^2 by ring,map_div₀,map_mul,map_pow,
      div_le_one₀ (pow_pos htp 2)] at h₁
    apply (mul_lt_mul_iff_right₀ (htp.trans hc)).mp
    exact h₁.trans_lt (by rw [pow_two];exact mul_lt_mul_of_pos_right hc htp)
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  obtain ⟨hr,hg⟩ := second_sixth_tight_at q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆ ht hc hhi hs₁
  obtain ⟨hm,hμ,_,hB0,_,_,_,hy,_,_,_,hμB,_⟩ := he
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB0)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have bound (j : Fin 6) : V (secondMidOther d.μ d.A j) ≤ V d.B := by
    have h := (hv _).mp ⟨d.y j,rfl⟩
    rwa [hy,map_div₀,div_le_one₀ hp] at h
  have hb' : V secondFiniteShiftedB ≤ V d.B := bound 0
  have hg' : V (d.μ*u.g) ≤ V d.B := bound 1
  have hrat : V (algebraMap ℚ PencilSource (3/8))≤1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h29 : V (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have h29' : V (d.μ*(algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29))≤V d.B := by
    rw [map_mul,map_mul,h29,mul_one]
    exact (mul_le_of_le_one_right zero_le hrat).trans hμB
  have hβ : V (d.μ*secondFiniteShiftedB)≤V d.B := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hμ.le).trans hb'
  have hb₁ := V.map_add_le hβ h29'
  unfold secondFiniteShiftedB at hb₁
  rw [←mul_add,sub_add_cancel,map_mul] at hb₁
  rw [map_mul] at hg'
  have hmax : V d.μ*max (max (V u.b) (V u.g)) 1≤V d.B := by
    rw [valuation_mul_max,valuation_mul_max,mul_one]
    exact max_le (max_le hb₁ hg') hμB
  change V B=_ at hB
  change V (σ*u.r)≤V B at hr
  change V (2*σ*u.r-u.g)<V B at hg
  rw [hB] at hr hg
  have hl := (mul_lt_mul_of_pos_left hg
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm))).trans_le hmax
  refine ⟨hr,hmax,?_⟩
  have hg₀ : i (d.y 1)=d.μ*u.g/d.B := hy 1
  have hr₀ : i (d.y 2)=d.μ*σ*u.r/d.B := hy 2
  have hstrict : V (i (-(d.y 1)+2*d.y 2))<1 := by
    rw [map_add,map_neg,map_mul,map_ofNat,hg₀,hr₀,
      show -(d.μ*u.g/d.B)+2*(d.μ*σ*u.r/d.B)=d.μ*(2*σ*u.r-u.g)/d.B by ring,
      map_div₀,map_mul]
    exact (div_lt_one₀ hp).mpr hl
  have hres := strict_zero V i (primeToField_injective (secondIdeal q)) hv _ hstrict
  rw [map_add,map_neg,map_mul,map_ofNat] at hres
  exact hres

#print axioms second_sixth_projection

theorem second_pair_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q)
    (j : ℕ) (hj : j=5 ∨ j=6) :
    let ρ := IsLocalRing.residue (secondDVR q)
    let a := if j=6 then ρ (d.w 0) else ρ (d.y 0)
    let f := if j=6 then ρ (d.w 1) else ρ (d.y 1)
    let s := if j=6 then ρ (d.w 2) else ρ (d.y 2)
    (-8)*a-3*ρ d.P*s-2*ρ d.S*f=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  have ht0 : z.t≠0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans ht).ne'
  have hc0 : z.c≠0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans (ht.trans hc)).ne'
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hs' := (second_fifth_tight q ha hd hf ht hc hs).1
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  obtain ⟨hr',hμb,_⟩ := second_sixth_projection q ha hd hf ht hc hhi hs d he
  obtain ⟨hm,_,ha',hb',hP,hS,hw,hy,_,_,_,_,_,hpair,_⟩ := he
  have hμ : V d.μ=V (z.t/z.c) ∨ V d.μ=V σ := by
    have hp := (_root_.map_ne_zero V).mpr hm
    rcases hpair with h|⟨_,h⟩
    · have h' := (residue_unit V i hi hv d.S).mp (by rw [h];exact one_ne_zero)
      rw [hS,map_div₀,div_eq_one_iff_eq hp] at h'
      exact Or.inr h'.symm
    have h' := (residue_unit V i hi hv d.P).mp (by rw [h];exact one_ne_zero)
    rw [hP,map_div₀,div_eq_one_iff_eq hp] at h'
    exact Or.inl h'.symm
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  obtain ⟨x₀,x₁,x₂,x₃,x₄,h0,h1,h2,h3,h4,hr⟩ := second_pair_coefficients q A B ha0 hb0
    hA' h₁ h₂ h₃ h₅ hd h₄ h₆ ht hc (hs'.trans hA.ge) (hr'.trans hB.ge) j hj
  have H2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  rcases hj with rfl|rfl
  · have hb : V d.μ*V B ≤ V d.B := by
      change V B=_ at hB
      rw [hB]
      exact hμb
    have h := low_pair_limit V z.t z.c secondFiniteShiftedB u.r u.g d.μ d.B B x₀ x₁ x₂ x₃ x₄
      H2 ht hc hhi hμ hb hb0 h0 h1 h2 h3 h4 hr
    exact pair_to_residue V i hi hv z.t z.c d.μ d.B secondFiniteShiftedB u.g u.r d.P d.S
      (d.y 0) (d.y 1) (d.y 2) ht0 hc0 hm hb' hP hS (hy 0) (hy 1) (hy 2) h
  have hh : V d.μ*V A ≤ V d.A := by
    change V A=_ at hA
    rw [hA]
    exact hμa
  have h := low_pair_limit V z.t z.c actualSecondShiftedA z.s z.f d.μ d.A A x₀ x₁ x₂ x₃ x₄
    H2 ht hc hhi hμ hh ha0 h0 h1 h2 h3 h4 hr
  exact pair_to_residue V i hi hv z.t z.c d.μ d.A actualSecondShiftedA z.f z.s d.P d.S
    (d.w 0) (d.w 1) (d.w 2) ht0 hc0 hm ha' hP hS (hw 0) (hw 1) (hw 2) h

#print axioms second_pair_projection

theorem second_fourth_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    (-ρ (d.y 5))*ρ d.S/3-2*ρ d.P*ρ d.S*ρ (d.w 1)*ρ (d.y 1)/3+
      2*(ρ d.P)^2*ρ (d.w 2)*ρ (d.y 2)=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let i := primeToField (secondIdeal q)
  have htp := zero_lt_one.trans ht
  have hs₁ : V z.s < V z.t := by
    have h₀ := (second_fifth_tight q ha hd hf ht hc hs).1
    have h₁ : V (z.c/z.t^2*z.s)≤1 :=
      h₀.trans (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
    rw [show z.c/z.t^2*z.s=z.c*z.s/z.t^2 by ring,map_div₀,map_mul,map_pow,
      div_le_one₀ (pow_pos htp 2)] at h₁
    apply (mul_lt_mul_iff_right₀ (htp.trans hc)).mp
    exact h₁.trans_lt (by rw [pow_two];exact mul_lt_mul_of_pos_right hc htp)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  obtain ⟨hm,hsm,ha',hb',hP,hS,hw,hy,_,hAB,hμz,hμB,_⟩ := he
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  obtain ⟨h,l,e,hh,hl,hξ,hr⟩ := second_actual_fourth q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
  have bound (b : PencilSource) (h : V b≤V A*V B) :
      V d.μ ^ 2*V b ≤ V d.A*V d.B := by
    apply (mul_le_mul_of_nonneg_left h zero_le).trans
    rw [pow_two,mul_mul_mul_comm]
    change V A=_ at hA
    change V B=_ at hB
    rw [hA,hB]
    exact mul_le_mul hμa hμb zero_le zero_le
  have hα : V actualSecondShiftedA ≤ V d.A := by
    have ha₀ : i (d.w 0)=actualSecondShiftedA/d.A := hw 0
    have hu := (hv _).mp ⟨d.w 0,rfl⟩
    rwa [ha₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))] at hu
  have hβ : V secondFiniteShiftedB ≤ V d.B := by
    have hb₀ : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
    have hu := (hv _).mp ⟨d.y 0,rfl⟩
    rwa [hb₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))] at hu
  have hsmall := (second_intermediate_high q ha hd d.μ d.A d.B hsm ha' hb' hAB hμz hμB hα hβ).2
  have hhη : i (d.y 5)=d.μ*(3*e)/d.A/d.B := by
    rw [←hξ]
    exact hy 5
  exact mixed_low_four V i hi hv z.t z.c d.μ d.A d.B z.s u.r z.f u.g secondFiniteActualH0.snd
    e h l (secondAdic_nat_unit q 3 (by decide)) ht hc hs₁ hm ha' hb' hsmall
    (bound h hh) (bound l hl) hr d.P d.S (d.w 1) (d.y 1) (d.w 2) (d.y 2) (d.y 5)
    hP hS (hw 1) (hy 1) (hw 2) (hy 2) hhη

#print axioms second_fourth_projection


theorem second_seventh_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    ρ (d.y 5)/2-6*(ρ (d.w 0)*ρ (d.y 1)+ρ (d.y 0)*ρ (d.w 1))-
      4*(ρ (d.w 0)*ρ (d.y 2)+ρ (d.y 0)*ρ (d.w 2))-
      2*ρ d.P*(ρ (d.w 1)*ρ (d.y 2)+ρ (d.y 1)*ρ (d.w 2))-
      2*ρ d.S*ρ (d.w 1)*ρ (d.y 1)/3-ρ d.J=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  let π := z.t/z.c
  have ht0 : z.t≠0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans ht).ne'
  have hs₀ := (second_fifth_tight q ha hd hf ht hc hs).1
  have hr₀ := (second_sixth_projection q ha hd hf ht hc hhi hs d he).1
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  obtain ⟨hm,hsm,ha',hb',hP,hS,hw,hy,hJ,hAB,hμz,hμB,_⟩ := he
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  obtain ⟨O,L,Q₀,E,e,hO,hL,hQ₀,hE,hξ,hr⟩ := second_seventh_coefficients q A B
    ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆ ht hc (hs₀.trans hA.ge) (hr₀.trans hB.ge)
  have hsc : (V d.μ)^2*(V A*V B) ≤ V d.A*V d.B := by
    rw [pow_two,mul_mul_mul_comm]
    change V A=_ at hA
    change V B=_ at hB
    rw [hA,hB]
    exact mul_le_mul hμa hμb zero_le zero_le
  have hα : V actualSecondShiftedA ≤ V d.A := by
    have ha₀ : i (d.w 0)=actualSecondShiftedA/d.A := hw 0
    have hu := (hv _).mp ⟨d.w 0,rfl⟩
    rwa [ha₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))] at hu
  have hβ : V secondFiniteShiftedB ≤ V d.B := by
    have hb₀ : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
    have hu := (hv _).mp ⟨d.y 0,rfl⟩
    rwa [hb₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))] at hu
  have hsmall := (second_intermediate_high q ha hd d.μ d.A d.B hsm ha' hb' hAB hμz hμB hα hβ).2
  have hhη : i (d.y 5)=d.μ*(3*e)/d.A/d.B := by
    rw [←hξ]
    exact hy 5
  have h3 : V 3=1 := secondAdic_nat_unit q 3 (by decide)
  have hη : V d.μ*V e ≤ V d.A*V d.B := by
    have hvη := (hv _).mp ⟨d.y 5,rfl⟩
    rw [hhη,show d.μ*(3*e)/d.A/d.B=d.μ*(3*e)/(d.A*d.B) by field_simp] at hvη
    rwa [map_div₀,map_mul V d.A d.B,div_le_one₀
        (mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))
          (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))),
      map_mul,map_mul,h3,one_mul] at hvη
  have hμp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm)
  have hp : V π≤V d.μ := by
    have h := (hv _).mp ⟨d.P,rfl⟩
    rwa [hP,map_div₀,div_le_one₀ hμp] at h
  have hσ : V σ≤V d.μ := by
    have h := (hv _).mp ⟨d.S,rfl⟩
    rwa [hS,map_div₀,div_le_one₀ hμp] at h
  have hδ := small_seventh V z.t z.c d.μ d.A d.B A B O L Q₀ ht hc hp hσ hsc hO hL hQ₀
  have hs' : i (d.w 2)=d.μ*(σ*z.s)/d.A := by
    rw [←mul_assoc]
    exact hw 2
  have hr' : i (d.y 2)=d.μ*(σ*u.r)/d.B := by
    rw [←mul_assoc]
    exact hy 2
  refine mixed_low_seven V i hi hv π σ d.μ d.A d.B actualSecondShiftedA
    secondFiniteShiftedB z.f u.g (σ*z.s) (σ*u.r) e secondFiniteActualH0.snd
    secondFiniteActualH1.snd E _ h3 (secondAdic_nat_unit q 4 (by decide)) hm hsm hσ ha' hb'
    hη hsmall hE hδ ?_ d.P d.S (d.w 0) (d.y 0) (d.w 1) (d.y 1) (d.w 2) (d.y 2) (d.y 5) d.J
    hP hS (hw 0) (hy 0) (hw 1) (hy 1) hs' hr' hhη hJ
  unfold σ π z u
  unfold z at ht0
  apply mul_left_cancel₀ (pow_ne_zero 2 ht0)
  rw [mul_zero,hr]
  field_simp
  ring

#print axioms second_seventh_projection

theorem second_tenth_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    let P := ρ d.P
    let S := ρ d.S
    let a := ρ (d.w 0)
    let f := ρ (d.w 1)
    let s := ρ (d.w 2)
    let Q₁ := ρ (d.w 3)
    let b := ρ (d.y 0)
    let g := ρ (d.y 1)
    let r := ρ (d.y 2)
    let Q₂ := ρ (d.y 3)
    let n := ρ (d.y 4)
    let η := ρ (d.y 5)
    (-8)*a*b+n/3-9*P*(a*r+b*s)-4*P^2*s*r+
      S*(2*η/3-6*(a*g+b*f)-2*ρ d.J)-4*P*S*(f*r+g*s)/3+2*P*S*(Q₁*r+Q₂*s)/3=0 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  let π := z.t/z.c
  have hs₀ := (second_fifth_tight q ha hd hf ht hc hs).1
  have hr₀ := (second_sixth_projection q ha hd hf ht hc hhi hs d he).1
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  have hsm₀ := (second_fifth_projection q ha hd hf ht hc hs d he).1
  obtain ⟨hm,hsm,ha',hb',hP,hS,hw,hy,hJ,hAB,hμz,hμB,_⟩ := he
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  have hα : V actualSecondShiftedA ≤ V d.A := by
    have ha₀ : i (d.w 0)=actualSecondShiftedA/d.A := hw 0
    have hu := (hv _).mp ⟨d.w 0,rfl⟩
    rwa [ha₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))] at hu
  have hβ : V secondFiniteShiftedB ≤ V d.B := by
    have hb₀ : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
    have hu := (hv _).mp ⟨d.y 0,rfl⟩
    rwa [hb₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))] at hu
  have hsmall := (second_intermediate_high q ha hd d.μ d.A d.B hsm ha' hb' hAB hμz hμB hα hβ).1
  rw [map_mul] at hsmall
  have hμx : V d.μ*V (z.x*secondFiniteActualH.snd)≤V d.A*V d.B := by
    have hhη : i (d.y 5)=d.μ*(z.x*secondFiniteActualH.snd)/(d.A*d.B) := by
      rw [show d.μ*(z.x*secondFiniteActualH.snd)/(d.A*d.B)=
        d.μ*(z.x*secondFiniteActualH.snd)/d.A/d.B by field_simp]
      exact hy 5
    have hvη := (hv _).mp ⟨d.y 5,rfl⟩
    rwa [hhη,map_div₀,map_mul V d.A d.B,div_le_one₀
        (mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))
          (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))),map_mul] at hvη
  have hμp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm)
  have hp : V π≤V d.μ := by
    have h := (hv _).mp ⟨d.P,rfl⟩
    rwa [hP,map_div₀,div_le_one₀ hμp] at h
  have hσ : V σ≤V d.μ := by
    have h := (hv _).mp ⟨d.S,rfl⟩
    rwa [hS,map_div₀,div_le_one₀ hμp] at h
  have hs' : i (d.w 2)=d.μ*(σ*z.s)/d.A := by
    rw [←mul_assoc]
    exact hw 2
  have hr' : i (d.y 2)=d.μ*(σ*u.r)/d.B := by
    rw [←mul_assoc]
    exact hy 2
  have hμA : V d.μ*V A≤V d.A := by
    change V A=_ at hA
    rw [hA]
    exact hμa
  have hμB' : V d.μ*V B≤V d.B := by
    change V B=_ at hB
    rw [hB]
    exact hμb
  obtain ⟨e,hξ,hrow⟩ := second_tenth_coefficients q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
    ht hc (hs₀.trans hA.ge) (hr₀.trans hB.ge) d.μ d.A d.B hsm
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))
    hsm₀ hμA hμB' hp hσ hα hβ hAB hμx hsmall
  have hQ : i (d.w 3)=d.μ*(trueParam*Q secondTrueY false)/d.A := by
    rw [←mul_assoc]
    exact hw 3
  have hhη : i (d.y 5)=d.μ*(3*e)/d.A/d.B := by
    rw [←hξ]
    exact hy 5
  exact mixed_low_ten V i hi hv π σ d.μ d.A d.B actualSecondShiftedA secondFiniteShiftedB
    z.f u.g (σ*z.s) (σ*u.r) (trueParam*secondN) e secondFiniteActualH1.snd
    (trueParam*Q secondTrueY false) (Q secondTrueY true) hm ha' hb' hrow d.P d.S
    (d.w 0) (d.y 0) (d.w 1) (d.y 1) (d.w 2) (d.y 2) (d.w 3) (d.y 3) (d.y 4) (d.y 5) d.J
    hP hS (hw 0) (hy 0) (hw 1) (hy 1) hs' hr' hQ (hy 3) (hy 4) hhη hJ

#print axioms second_choose_high
#print axioms second_tenth_projection


#print axioms second_fifth_tight
#print axioms second_fifth_projection

end
end MultiplicationBudget.BReflection.Semilinear



