import SecondPoleLinkPeakPolarBands
import SecondPoleLinkPeakSixRange
import SecondPoleLinkPeakMixedOrigin
import SecondPoleLinkPeakPlaces
import FirstPeakSixFork
import SecondPoleLinkPeakUpperOffset
import SecondPoleLinkShiftTEnd
import SecondPoleLinkPeakWideFrame

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakObstruction (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]

/-- Cleared simultaneous linear and terminal obstructions, with the
four coefficients carrying the second parameter set to zero. -/
def cleared {F : Type} [CommRing F] (y : Fin 31→F) :=
  (4*y 28*y 29-5*y 25)*
   (-14*y 28^2*y 29^2+20*y 28*y 25*y 29-5*y 25^2+12*y 24*y 29^2-15*y 21*y 29)

theorem cleared_ne : (cleared MvPolynomial.X : MvPolynomial (Fin 31) ℚ)≠0 := by
  intro h
  let y : Fin 31→ℚ := fun i=>if i=28 ∨ i=29 then 1 else 0
  have v := congrArg (MvPolynomial.aeval y) h
  norm_num [cleared,y] at v

omit [CharZero K] in
theorem reduced_relation (x : Fin 9→K) (y : Fin 31→K)
    (a : y 30=0) (b : y 27=0) (d : y 26=0) (e : y 23=0) :
    relation (code x y 0)=3888*(4*y 28-5*y 25)*
      (-14*y 28^2+20*y 28*y 25-5*y 25^2+12*y 24-15*y 21) := by
  simp only [relation,code,a,b,d,e]
  ring

theorem generic (t y : Fin 31→K) (h : AlgebraicIndependent ℚ t)
    (a : y 30=0) (b : y 27=0) (d : y 26=0) (e : y 23=0)
    (m : y 28=t 28) (p : y 25=t 25/t 29) (i : y 24=t 24) (l : y 21=t 21/t 29) :
    Generic y := by
  have aeval : Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin 31) ℚ→ₐ[ℚ] K) := h
  have hn : cleared t≠0 := by
    simpa only [cleared,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,MvPolynomial.aeval_X]
      using (map_ne_zero_iff _ aeval).mpr cleared_ne
  have z := h.ne_zero 29
  constructor
  · intro j
    rw [linearForm,a,b,m,p] at j
    apply left_ne_zero_of_mul hn
    linear_combination (norm := (field_simp;ring)) (-(t 29)/12)*j
  intro x f
  rw [reduced_relation x y a b d e,m,p,i,l] at f
  apply hn
  unfold cleared
  linear_combination (norm := (field_simp;ring)) ((t 29)^3/3888)*f

theorem ratios_generic (A : ValuationSubring K) [CharZero (ResidueField A)]
    [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
    (z : Fin 31→K)
    (he : ∀ j, MultiplicationBudget.StagesB.dst₂ j%2=0 → z j=constants K j)
    (hs : ∀ j, MultiplicationBudget.StagesB.dst₂ j%2=1 → A.valuation (z j)<1) :
    Generic (red A ∘ Labels.ratios z) := by
  let m := Labels.ratios z
  let t : Fin 31→ResidueField A := fun i=>red A (constants K i)
  have a : AlgebraicIndependent ℚ t := residual_labels hc
  have u : z 29=constants K 29 := he _ (by decide)
  have v : A.valuation (z 29)=1 := by rw [u,unit_coeff hc]
  have n : z 29≠0 := A.valuation.ne_zero_iff.mp (v.trans_ne one_ne_zero)
  have odd (i : Fin 31) (hi : i.val%2≠0) (e : z i=constants K i) :
      red A (m i)=t i/t 29 := by
    have b : A.valuation (m i)≤1 := by
      rw [show m i=z i/z 29 from ite_eq_right hi,map_div₀,e,unit_coeff hc,v,div_one]
    apply (eq_div_iff (a.ne_zero 29)).mpr
    change _ * red A (constants K 29)=red A (constants K i)
    rw [←u,←red_mul b v.le,show m i=z i/z 29 from ite_eq_right hi,div_mul_cancel₀ _ n,e]
  have small (i : Fin 31) (hi : MultiplicationBudget.StagesB.dst₂ i%2=1) :
      red A (m i)=0 := by
    have s : A.valuation (m i)<1 := by
      unfold m Labels.ratios
      split
      · exact hs i hi
      rw [map_div₀,v,div_one]
      exact hs i hi
    exact (red_vanish s.le).mpr s
  exact generic t (red A ∘ m) a (small 30 (by decide)) (small 27 (by decide))
    (small 26 (by decide)) (small 23 (by decide)) (congrArg (red A) (he 28 (by decide)))
    (odd 25 (by decide) (he _ (by decide))) (congrArg (red A) (he 24 (by decide)))
    (odd 21 (by decide) (he _ (by decide)))

#print axioms cleared
#print axioms cleared_ne
#print axioms reduced_relation
#print axioms generic
#print axioms ratios_generic
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixPole1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixPole2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixPole3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixPole4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixPole5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixPole6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixPole7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixPole8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixPole9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing

variable {Ω : Type} [Field Ω] [CharZero Ω]


variable [IsAlgClosed Ω] (f : PencilSource→+*Ω)

/-- With integral normalized t the constant cannot have a pole,
even before imposing odd inertia on the original place. -/
theorem second_peak_six_pole (q : SecondActualPrime)
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1)
    (ht : U.valuation (secondPeakInputAt f Z B).t.fst≤1)
    (hk : 1<U.valuation (secondPeakInputAt f Z B).c.fst) :
    False := by
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let _ : CharZero (ResidueField U) := residual_charZero hc
  let z := f ∘ secondOriginalTargetLabels
  let v := U.valuation
  let w := secondPeakInputAt f Z B
  have labels (j : Fin 31) : v (z j)≤1 := (hu.le_one _).mpr (second_target_integral q j)
  have exactLabel (j : Fin 31) (e : dst₂ j%2=0) : z j=f (secondTrueY j) := by
    change f (secondOriginalTargetLabels j)=_
    rw [secondOriginalTargetLabels,MultiplicationBudget.StagesB.scale,e,pow_zero,mul_one] <;> rfl
  have unit : v (z 29)=1 := by
    rw [exactLabel 29 (by decide)]
    exact (hu.eq_one _).mpr (secondAdic_trueLabels_unit q 29)
  have tiny (j : Fin 31) (e : dst₂ j%2=1) : v (z j)<1 := by
    apply (hu.lt_one _).mpr
    rw [secondV,secondAdic_target_exact,e,pow_one]
    exact secondAdic_trueParam_small q
  obtain ⟨ρ,hr⟩ := IsAlgClosed.exists_pow_nat_eq Z (by decide : 0<2)
  have hn : ρ≠0 := fun e=>hZ (by rw [←hr,e,sq,zero_mul])
  have hr' : v ρ<1 := peak_take_root 2 (by rw [←map_pow,hr];exact hs)
  have vf : v w.f.fst=1 := by rw [show w.f.fst=1 from hf,map_one]
  obtain ⟨live,small⟩ := h.polar_entries hc ha vf ht hk
  have M : PolarFinite.Physical U z ρ B w := by
    refine ⟨?_,hn,hr',labels,unit,?_,hf,hk,?_⟩
    · rw [hr];exact h
    · rw [JetFinite.direction,hr];exact live
    rw [JetFinite.direction,hr]
    exact small
  have et (j : Fin 31) (e : dst₂ j%2=0) : z j=constants Ω j := by
    rw [exactLabel j e]
    change f (baseEmbedding familyTwo familyTwo_injective (C (vars 31 j)))=
      f (fieldEmbedding familyTwo familyTwo_injective (algebraMap PencilBase PencilField (C (vars 31 j))))
    rw [fieldEmbedding_poly]
  exact M.forbidden (PolarFinite.ratios_generic U hc z et tiny) hc

theorem second_six_scaled_t (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (root : Z^3=(f secondOriginalEvenRow.f)⁻¹)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1) :
    1<U.valuation (secondPeakInputAt f Z B).t.fst := by
  by_contra! ht
  rcases le_or_gt (U.valuation (secondPeakInputAt f Z B).c.fst) 1 with hk|hk
  · exact second_peak_six_compact f q ho U hu hZ hs root h ha hf ht hk
  exact second_peak_six_pole f q U hu hZ hs h ha hf ht hk

def secondSteepSixPeak (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let v := secondV q
  secondSixPeak q ∧ (v z.f)^4 < (v z.t)^3

theorem second_six_steep (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSteepSixPeak q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let z := secondOriginalEvenRow
  let v := secondV q
  obtain ⟨U,A,B,hu,hA,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  let V := U.valuation
  have hp : 0<V (f z.f) := zero_lt_one.trans ((hu.one_lt _).mpr h.1)
  have er : V A^3=(V (f z.f))⁻¹ := by rw [←map_pow,hA,map_inv₀]
  refine ⟨h,?_⟩
  by_contra! e
  apply (second_six_scaled_t f q ho U hu h₀ h₁ hA H ha hf).not_ge
  change V (A^4*f z.t)≤1
  have ht : V (f z.t)^3≤V (f z.f)^4 := by
    rw [←map_pow,←map_pow,←map_pow,←map_pow,hu.le,map_pow,map_pow]
    exact e
  apply peak_take_weak_root (by decide : (3:ℕ)≠0)
  rw [map_mul,map_pow,mul_pow,←pow_mul,show 4*3=3*4 by decide,pow_mul,er,
    inv_pow,mul_comm,←div_eq_mul_inv]
  exact (div_le_one₀ (pow_pos hp _)).mpr ht

open scoped Classical in
theorem second_six_final_cut (ι : Fintype SecondActualPrime) :
    (secondOddPoles ι).filter secondSixPeak=(secondOddPoles ι).filter secondSteepSixPeak := by
  ext q
  rw [Finset.mem_filter,Finset.mem_filter]
  exact and_congr_right fun hq => ⟨second_six_steep q ((mem_secondOddPoles ι q).mp hq).2,
    fun h=>h.1⟩

open scoped Classical in
theorem I₂_mod_steep_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSteepSixPeak).card+(S.filter secondEightPeak).card)%2 := by
  have e := I₂_mod_four_regions ι
  dsimp only at e
  rw [second_six_final_cut] at e
  exact e

#print axioms second_peak_six_pole
#print axioms second_six_scaled_t
#print axioms secondSteepSixPeak
#print axioms second_six_steep
#print axioms second_six_final_cut
#print axioms I₂_mod_steep_regions

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakFork (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def peakSixFork (v : Valuation K Γ) (f t s c : K) : Prop :=
  v (f^2*(c/t^2)^3)<1 ∧
  ((v (f^2*(t/c)^3)<1 ∧ v (c*s/(f*t^2))=1) ∨
   (v (t^2/(s*f))=1 ∧ v (3*(t^2/(s*f))+1)<1))

theorem peak_six_ratios (f t s c Z : K) (r : Z^3=f⁻¹) (nz : Z≠0) :
    let T := Z^4*t
    let S := Z^5*s
    let C₀ := Z^6*c
    f^2*(c/t^2)^3=(C₀/T^2)^3 ∧ f^2*(t/c)^3=(T/C₀)^3 ∧
      c*s/(f*t^2)=C₀*S/T^2 ∧ t^2/(s*f)=S⁻¹*T^2 := by
  have e : f=(Z^3)⁻¹ := by rw [r,inv_inv]
  dsimp only
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv]
    field_simp
    all_goals ring

theorem PeakOver.six_fork {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ]
    {v : Valuation K Γ} {f : K→+*L} {u : Valuation L Δ} (h : PeakOver v f u)
    (F t s c : K) (m : peakSixFork u (f F) (f t) (f s) (f c)) :
    peakSixFork v F t s c := by
  unfold peakSixFork
  rw [←h.lt_one (F^2*(c/t^2)^3),←h.lt_one (F^2*(t/c)^3),←h.eq_one (c*s/(F*t^2)),
    ←h.eq_one (t^2/(s*F)),←h.lt_one (3*(t^2/(s*F))+1)]
  simp only [map_add f,map_mul f,map_div₀ f,map_pow f,map_one f,map_ofNat f]
  exact m

theorem peak_six_magnitude (v : Valuation K Γ) (F t s c Z : K)
    (r : Z^3=F⁻¹) (nz : Z≠0)
    (ht : 1<v (Z^4*t))
    (alt : let S := Z^5*s
           let T := Z^4*t
           let C₀ := Z^6*c
           (v T<v C₀ ∧ v C₀<v T^2 ∧ v C₀*v S=v T^2) ∨
             (v S=v T^2 ∧ v C₀<v S ∧ v (3*(S⁻¹*T^2)+1)<1)) :
    peakSixFork v F t s c := by
  obtain ⟨a,b,d,e⟩ := peak_six_ratios F t s c Z r nz
  have p := zero_lt_one.trans ht
  have q := pow_pos p 2
  rw [peakSixFork,a,b,d,e]
  rcases alt with ⟨i,j,k⟩|⟨i,j,k⟩
  · refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
    · rw [map_pow,map_div₀,map_pow]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ q).mpr j) (by decide)
    · rw [map_pow,map_div₀]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ (p.trans i)).mpr i) (by decide)
    rw [map_div₀,map_mul,map_pow,k,div_self q.ne']
  refine ⟨?_,Or.inr ⟨?_,k⟩⟩
  · rw [map_pow,map_div₀,map_pow]
    exact pow_lt_one₀ zero_le ((div_lt_one₀ q).mpr (j.trans_eq i)) (by decide)
  rw [map_mul,map_inv₀,map_pow,i,inv_mul_cancel₀ q.ne']

#print axioms peakSixFork
#print axioms peak_six_ratios
#print axioms PeakOver.six_fork
#print axioms peak_six_magnitude

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.six_wide (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a.fst<1) (f : w.f.fst=1) (t : 1<A.valuation w.t.fst) :
    let v := A.valuation
    (v w.t.fst<v w.c.fst ∧ v w.c.fst<v w.t.fst^2 ∧ v w.c.fst*v w.s.fst=v w.t.fst^2) ∨
      (v w.s.fst=v w.t.fst^2 ∧ v w.c.fst<v w.s.fst ∧ v (3*(w.s.fst⁻¹*w.t.fst^2)+1)<1) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have b : A.valuation w.b.fst<1 := by rw [h.pure.2.1,map_zero];exact zero_lt_one
  have g : A.valuation w.g.fst<1 := by rw [h.pure.2.2.2.2.1,map_zero];exact zero_lt_one
  have f0 : A.valuation w.f.fst=1 := by rw [f,map_one]
  rcases Wide.sixth_fork h.even hc a b f0 g t with ⟨_,_,_,j⟩|⟨i,j,_,k⟩
  · exact Or.inl j
  refine Or.inr ⟨i,j,?_⟩
  let z := w.s.fst⁻¹*w.t.fst^2
  have k' : reads A z (-red A w.f.fst/3) := k
  have o := reads.of_le (show A.valuation (1:K)≤1 by rw [map_one])
  have u := ((k'.twice.add k').add o)
  rw [f,red_one,show (2:K)*z+z+1=3*z+1 by ring,
    show (2:ResidueField A)*(-1/3)+(-1/3)+1=0 by norm_num] at u
  exact (red_vanish u.1).mp u.2

#print axioms PeakData.six_wide
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixReduction1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixReduction2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixReduction3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixReduction4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixReduction5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixReduction6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixReduction7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixReduction8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixReduction9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- Necessary alternatives stated in original coordinates, without
retaining the valuation extension used for the physical chart. -/
theorem second_six_fork (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) :
    let z := secondOriginalEvenRow
    peakSixFork (secondV q) z.f z.t z.s z.c := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  let z := secondOriginalEvenRow
  obtain ⟨U,A,B,hu,hr,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  have ht := second_six_scaled_t f q ho U hu h₀ h₁ hr H ha hf
  have hc := second_peak_center_above f q U hu
  exact hu.six_fork z.f z.t z.s z.c (peak_six_magnitude _ _ _ _ _ A hr h₀ ht
    (H.six_wide hc ha hf ht))

def secondSixMiddle (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondSteepSixPeak q ∧ v (z.f^2*(z.c/z.t^2)^3)<1 ∧
    v (z.f^2*(z.t/z.c)^3)<1 ∧ v (z.c*z.s/(z.f*z.t^2))=1

def secondSixUpper (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondSteepSixPeak q ∧ v (z.f^2*(z.c/z.t^2)^3)<1 ∧
    v (z.t^2/(z.s*z.f))=1 ∧ v (3*(z.t^2/(z.s*z.f))+1)<1

theorem second_six_roots (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSixMiddle q ∨ secondSixUpper q := by
  have j := second_six_steep q ho h
  obtain ⟨p,r|r⟩ := second_six_fork q ho h
  · exact Or.inl ⟨j,p,r⟩
  exact Or.inr ⟨j,p,r⟩

theorem second_six_separate (q : SecondActualPrime)
    (m : secondSixMiddle q) (u : secondSixUpper q) : False := by
  let z := secondOriginalEvenRow
  let v := secondV q
  have p : v (z.c*z.s/(z.f*z.t^2))=1 := m.2.2.2
  have k : v (z.t^2/(z.s*z.f))=1 := u.2.2.1
  have f0 : z.f≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.1.1.1).ne'
  have t0 : z.t≠0 := by
    intro e
    rw [e,zero_pow (by decide),zero_div,map_zero] at k
    exact zero_ne_one k
  have d : z.s≠0 := by
    intro e
    rw [e,zero_mul,div_zero,map_zero] at k
    exact zero_ne_one k
  have c0 : z.c≠0 := by
    intro e
    rw [e,zero_mul,zero_div,map_zero] at p
    exact zero_ne_one p
  have c : v (z.c/z.f^2)=1 := by
    rw [show z.c/z.f^2=z.c*z.s/(z.f*z.t^2)*(z.t^2/(z.s*z.f)) by field_simp,
      map_mul,p,k,one_mul]
  have e : v (z.t^3/z.f^4)<1 := by
    rw [show z.t^3/z.f^4=z.f^2*(z.t/z.c)^3*(z.c/z.f^2)^3 by field_simp,
      map_mul,map_pow,c,one_pow,mul_one]
    exact m.2.2.1
  rw [map_div₀,map_pow,map_pow,div_lt_one₀ (pow_pos (zero_lt_one.trans m.1.1.1) _)] at e
  exact m.1.2.not_ge e.le

open scoped Classical in
theorem I₂_mod_six_fork (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      ((S.filter secondSixMiddle).card+(S.filter secondSixUpper).card)+
      (S.filter secondEightPeak).card)%2 := by
  let S := secondOddPoles ι
  have step : (S.filter secondSixPeak).card=
      (S.filter secondSixMiddle).card+(S.filter secondSixUpper).card := by
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : secondSixPeak q
    · rcases second_six_roots q ((mem_secondOddPoles ι q).mp hq).2 h with m|u
      · simp [h,m,second_six_separate q m]
      have hn : ¬secondSixMiddle q := fun m=>second_six_separate q m u
      simp [h,hn,u]
    have n : ¬secondSixMiddle q := fun m=>h m.1.1
    have k : ¬secondSixUpper q := fun m=>h m.1.1
    simp [h,n,k]
  rw [←step]
  exact I₂_mod_four_regions ι

#print axioms second_six_fork
#print axioms secondSixMiddle
#print axioms secondSixUpper
#print axioms second_six_roots
#print axioms second_six_separate
#print axioms I₂_mod_six_fork

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakLast (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

namespace PeakUpper
variable [Algebra PencilField K] (d : PeakUpper A y w) (hc : CenteredAtZero A.valuation)
include d hc

theorem limits :
    let Y := NormalB.target y
    let F := peakShift Y w
    let n := (F 5).N.snd
    let v := A.valuation
    v n=1 ∧ v ((F 7).D.snd-n*w.f.fst)<1 ∧ v ((F 5).Xs.snd-2*n*w.f.fst)<1 ∧
      v (F 7).Cc.snd<1 ∧ v (F 7).U.snd<1 ∧ (F 7).Xs.snd= -2*w.g.snd := by
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let G := finiteHighTriple Y w 0
  let F := peakShift Y w
  let e := (P.coeff 11).snd
  let n := (F 5).N.snd
  let v := A.valuation
  let b := (W.coeff 1).snd
  let k := (L.coeff 3-P.coeff 11).snd
  let D := (V.coeff 6).fst-(W.coeff 2).fst
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨t,_,u,p,r,l⟩ := d.data.prefix_grade hc d.small
  have h7 : (P.coeff 7).snd-e*(V.coeff 4).fst=G.snd := by
    have h : P.coeff 7-P.coeff 11*V.coeff 4=G := by
      obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
      unfold P V G T
      rw [h7,(sectionT_ok hy w).P11,hh,hv,add_sub_cancel_right]
      rfl
    have h' := congrArg TrivSqZeroExt.snd h
    change (P.coeff 7).snd-((P.coeff 11).fst*(V.coeff 4).snd+e*(V.coeff 4).fst)=_ at h'
    rwa [show (P.coeff 11).fst=0 from (p 11).1,zero_mul,zero_add] at h'
  have hf : v w.f.fst=1 := by rw [d.unit,map_one]
  have he : v e<1 := by
    unfold e P T
    rw [←peak_forced_entry hy]
    exact d.data.entry_small hc d.small
  have a := d.fifth hc
  have h0 : v G.snd<1 := (d.data.prefix_limits hc d.small).2.2.2 a.2.1
  obtain ⟨hd,hx,hc',hu,hg⟩ := disp_odd_project v hy hT.cent hT.L7 hT.P10 h9 le_rfl
    (by rw [map_one];exact u) (by rw [map_one];exact p)
    (by rw [map_one];exact r) (by rw [map_one];exact l)
  have hb : v b<1 := (d.lower hc).2
  have hd' : v D≤1 := v.map_sub_le (u 6).2 (r 2).2
  obtain ⟨hC,hU⟩ := disp_odd_small v w.f.fst (P.coeff 7).snd G.snd e
    (V.coeff 6).fst (V.coeff 4).fst (T.coeff 8).fst ((T.coeff 6).fst-(V.coeff 2).fst)
    (F 7).Cc.snd (F 7).U.snd ((shiftR0 (Y/ₘT) V).coeff 5).snd hf.le
    (h0.trans_eq hf.symm) (by rw [hf,one_pow];exact he) ((u 6).2.trans_eq hf.symm)
    (u 4).2 (t 8).2 (v.map_sub_le (t 6).2 (u 2).2)
    (by rw [hf,one_pow];exact d.offset hc) h7 hc' hu
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hsf : v w.s.fst*v w.f.fst=v w.t.fst^2 := by rw [hf,mul_one,d.size]
  obtain ⟨hD,hX⟩ := disp_pole_middle v w.t.fst w.s.fst w.f.fst w.g.snd n D b k h2
    d.pole hsf hf.le hb a.1 hd' ((d.small_J hc).trans_eq hf.symm)
  change (F 7).D.snd= -k+(n+b)*(L.coeff 6).fst+D*(L.coeff 5).snd at hd
  change (F 5).Xs.snd= -2*k+2*(n+2*b)*(L.coeff 6).fst at hx
  change (F 7).Xs.snd= -2*(L.coeff 5).snd at hg
  have j : L.coeff 6=w.f := hT.L6
  have i : L.coeff 5=w.g := hT.L5
  rw [j,i] at hd
  rw [j] at hx
  rw [i] at hg
  rw [←hd,hf] at hD
  rw [←hx,hf] at hX
  rw [hf] at hC
  rw [hf,one_pow] at hU
  have hn : v n=1 := (d.leading hc).1
  exact ⟨hn,hD,hX,hC,hU,hg⟩

theorem impossible (e : A.valuation (3*(w.s.fst⁻¹*w.t.fst^2)+1)<1) : False := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let L := lOf Y T
  let F := peakShift Y w
  let n := (F 5).N.snd
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have h7 : v 7=1 := by simpa using hc.integer_unit 7 (by decide)
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h₇ : (F 7).row w.t w.c w.s w.r 0 0=0 := by
    have h : (F 7).row w.t w.c w.s w.r (L.coeff 7) 0=0 := d.data.raw_form 7 (by decide)
    rwa [show L.coeff 7=0 from hT.L7] at h
  have hn₇ : (F 7).N=0 := (shift_seven_coeff (T:=T) (P:=pOf Y T) (L:=L)
    (O:=Y%ₘT) (v_top hy hT.cent) (w_top hy hT.cent)).1
  obtain ⟨b0,b1,_,_,_,_,br₀,_,br₁,bz⟩ := d.data.shift_grade hc d.small 7 (by decide)
  obtain ⟨_,_,_,_,_,_,hT',_,hC,hS,hR⟩ := d.data.pure
  have r := shift_seven_read (F 7) w.t w.c w.s w.r hT' hC hS hR hn₇ h₇
  obtain ⟨hn,hD,hX,hcc,hU,hL⟩ := d.limits hc
  have hf : v w.f.fst=1 := by rw [d.unit,map_one]
  have hsf : v w.s.fst*v w.f.fst=v w.t.fst^2 := by rw [hf,mul_one,d.size]
  have e6 : v (w.s.fst*w.f.fst+3*w.t.fst^2)<v w.t.fst^2 := by
    have p : 0<v w.s.fst := by rw [d.size];exact pow_pos (zero_lt_one.trans d.pole) _
    have u : w.s.fst≠0 := v.pos_iff.mp p
    rw [d.unit,show w.s.fst*1+3*w.t.fst^2=w.s.fst*(3*(w.s.fst⁻¹*w.t.fst^2)+1)
      by field_simp;ring,map_mul,←d.size]
    exact mul_lt_of_lt_one_right p e
  have e5 := (d.fifth hc).2.2 hX
  dsimp only at r
  change (F 7).Xs.snd= -2*w.g.snd at hL
  rw [hL] at r
  have e7 := peak_seven v w.t.fst w.c.fst w.s.fst w.r.snd w.f.fst w.g.snd n
    (F 7).O.snd (F 7).L.snd (F 7).D.snd (F 7).Cc.snd (F 7).U.snd (F 7).V.fst
    (F 7).Xr.fst (F 7).Z.fst d.pole d.size hf d.const.le (d.lower hc).1
    (b0.2.trans (one_mul _).le) (b1.2.trans (one_mul _).le) hD hcc hU br₀.2 br₁.2 bz.2 r
  exact disp_pole_end v w.t.fst w.s.fst w.f.fst w.g.snd n h2 h3 h7 d.pole hn hsf e5 e6 e7

#print axioms limits
#print axioms impossible
end PeakUpper

theorem PeakData.six_middle [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1) (hf : w.f.fst=1)
    (ht : 1<A.valuation w.t.fst) :
    let v := A.valuation
    v w.t.fst<v w.c.fst ∧ v w.c.fst<v w.t.fst^2 ∧ v w.c.fst*v w.s.fst=v w.t.fst^2 := by
  rcases h.six_wide hc ha hf ht with e|⟨s,c,k⟩
  · exact e
  exact (PeakUpper.impossible ⟨h,ha,hf,ht,s,c⟩ hc k).elim

#print axioms PeakData.six_middle
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixMiddle1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixMiddle2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixMiddle3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixMiddle4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixMiddle5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixMiddle6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixMiddle7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixMiddle8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixMiddle9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- Complete the comparison on the original pencil. The extension
enters only in the proof of strict inequalities and equality of norms. -/
theorem second_six_middle (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSixMiddle q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  let z := secondOriginalEvenRow
  obtain ⟨U,A,B,hu,hr,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  have ht := second_six_scaled_t f q ho U hu h₀ h₁ hr H ha hf
  have hc := second_peak_center_above f q U hu
  obtain ⟨i,_,k⟩ := H.six_middle hc ha hf ht
  let v := U.valuation
  let T := A^4*f z.t
  let S := A^5*f z.s
  let D := A^6*f z.c
  change 1<v T at ht
  change v T<v D at i
  change v D*v S=v T^2 at k
  have p := zero_lt_one.trans ht
  have p2 := pow_pos p 2
  obtain ⟨_,a,b,_⟩ := peak_six_ratios (f z.f) (f z.t) (f z.s) (f z.c) A hr h₀
  refine ⟨second_six_steep q ho h,(second_six_fork q ho h).1,?_,?_⟩
  · apply (hu.lt_one _).mp
    simp only [map_mul f,map_pow f,map_div₀ f]
    rw [a,map_pow,map_div₀]
    exact pow_lt_one₀ zero_le ((div_lt_one₀ (p.trans i)).mpr i) (by decide)
  apply (hu.eq_one _).mp
  simp only [map_mul f,map_pow f,map_div₀ f]
  rw [b,map_div₀,map_mul,map_pow,k,div_self p2.ne']

open scoped Classical in
theorem I₂_mod_six_middle (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSixMiddle).card+(S.filter secondEightPeak).card)%2 := by
  let S := secondOddPoles ι
  have k : S.filter secondSixPeak=S.filter secondSixMiddle := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right fun hq =>
      ⟨second_six_middle q ((mem_secondOddPoles ι q).mp hq).2,fun h=>h.1.1⟩
  rw [←k]
  exact I₂_mod_four_regions ι

theorem second_six_band {q : SecondActualPrime} (h : secondSixMiddle q) : secondSixBand q :=
  ⟨h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2⟩

theorem second_wide_model (q : SecondActualPrime) (hq : secondGood q) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : ∃ d : SecondWide q, d.Valid :=
  second_wide_exists q hq (second_six_band (second_six_middle q ho h))

#print axioms second_six_band
#print axioms second_wide_model
#print axioms second_six_middle
#print axioms I₂_mod_six_middle

end
end MultiplicationBudget.BReflection.Semilinear
