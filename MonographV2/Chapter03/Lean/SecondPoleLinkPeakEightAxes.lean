import SecondPoleLinkPeakTenOdd
import SecondPoleLinkPeakEightHead
import SecondPoleLinkPeakEightBands
import FirstPeakOcticSmallEnd

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightForce1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightForce2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightForce3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightForce4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightForce5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightForce6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightForce7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightForce8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightForce9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail



theorem second_octic_no3 (q : SecondActualPrime) (hf : Odd (secondInertia q)) (d : secondK q) :
    d^2≠3 := by
  intro e
  obtain ⟨hy,odd⟩ := second_ten_odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-3
  let x : Unit → secondK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (secondY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (3:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_ofNat,←sq,r]
  have n := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have m : IsSquare (3:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using n)
  obtain ⟨u,hu⟩ := m
  rcases (show u≤1 ∨ 2≤u by omega) with lo|hi
  · have k := Nat.mul_le_mul lo lo
    omega
  have k := Nat.mul_le_mul hi hi
  omega


theorem second_octic_noNeg3 (q : SecondActualPrime) (hf : Odd (secondInertia q)) (d : secondK q) :
    d^2≠ -3 := by
  intro e
  obtain ⟨hy,odd⟩ := second_ten_odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-(-3)
  let x : Unit → secondK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_neg,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (secondY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_neg,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (-3:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_neg,map_ofNat,←sq,r]
  obtain ⟨u,hu⟩ := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have hu' := mul_self_nonneg u
  rw [←hu] at hu'
  norm_num at hu'


variable {q : SecondActualPrime} {σ : PencilSource} {d : OcticFrame q}

theorem second_octic_holes (ho : Odd (secondInertia q)) (x : secondK q) :
    x^2+6*x+6≠0 ∧ (2*x+3)^2+3≠0 := by
  constructor
  · intro h
    apply second_octic_no3 q ho (x+3)
    linear_combination h
  intro h
  apply second_octic_noNeg3 q ho (2*x+3)
  linear_combination h

theorem OcticFrame.Valid.unit_head
    (h : d.Valid secondOriginalEvenRow.d⁻¹ σ) : d.Head secondOriginalEvenRow.d⁻¹ 1 := by
  apply h.head
  rw [map_one,inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1]

/-- The last two coordinates used in maximizing the second column
cannot be its only nonzero entries. -/
theorem OcticFrame.Valid.active (h : d.Valid secondOriginalEvenRow.d⁻¹ σ)
    (ho : Odd (secondInertia q)) :
    let r := IsLocalRing.residue (secondDVR q)
    r (d.b 0)≠0 ∨ r (d.b 1)≠0 ∨ r (d.b 2)≠0 ∨ r (d.b 3)≠0 ∨ r (d.b 4)≠0 := by
  let r := IsLocalRing.residue (secondDVR q)
  dsimp only
  by_contra! e
  obtain ⟨b,g,t,p,l⟩ := e
  have ht : r d.topT=0 := by simp [r,OcticFrame.topT,b,p,l]
  have hh : r d.topH=r (d.b 5) := by simp [r,OcticFrame.topH,b]
  have v : r d.topH=0 ∧ r (d.b 6)=0 := by
    rcases h.unit_head with ⟨_,z,s⟩|⟨X,_,k,c⟩
    · exact ⟨z,by rw [s,ht,mul_zero]⟩
    rw [g,ht,map_one] at c
    have z : r d.topH=0 := by
      apply mul_right_cancel₀ (second_octic_holes ho (r X)).1
      linear_combination -6*c
    exact ⟨z,by rw [k,z,mul_zero]⟩
  rw [hh] at v
  obtain ⟨y,z⟩ := v
  obtain ⟨j,hj⟩ := h.liveB
  apply hj
  fin_cases j <;> assumption

#print axioms second_octic_no3
#print axioms second_octic_noNeg3
#print axioms second_octic_holes
#print axioms OcticFrame.Valid.unit_head
#print axioms OcticFrame.Valid.active

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightAxes1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightAxes2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightAxes3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightAxes4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightAxes5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightAxes6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightAxes7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightAxes8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightAxes9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source



open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

variable {q : SecondActualPrime} {σ : PencilSource} {d : OcticFrame q}

def OcticFrame.even (d : OcticFrame q) (j : Fin 4) : secondK q :=
  IsLocalRing.residue (secondDVR q) (d.a j)

def OcticFrame.odd (d : OcticFrame q) (j : Fin 7) : secondK q :=
  IsLocalRing.residue (secondDVR q) (d.b j)

/-- The exchanged chart and the ordinary chart use the same top
equations. The two extra coefficients occur only on one side. -/
def OcticFrame.Chart (d : OcticFrame q) (a f s b g t P Q : secondK q) : Prop :=
  let r := IsLocalRing.residue (secondDVR q)
  let n := d.odd 5
  Axes a f s b g t n P Q ∧
  r d.topH=H a b n ∧ r d.topT=T b P Q ∧
  f*g=d.even 1*d.odd 1 ∧ a*g+b*f=d.even 0*d.odd 1+d.odd 0*d.even 1 ∧
  Octic.Residual.Head a f b g n (d.odd 6) P Q

theorem OcticFrame.Valid.orient (h : d.Valid secondOriginalEvenRow.d⁻¹ σ)
    (ho : Odd (secondInertia q)) :
    let a := d.even
    let b := d.odd
    (b 3=0 ∧ b 4=0 ∧ d.Chart (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) 0 (a 3)) ∨
      (a 3=0 ∧ d.Chart (b 0) (b 1) (b 2) (a 0) (a 1) (a 2) (b 3) (b 4)) := by
  let r := IsLocalRing.residue (secondDVR q)
  let u := d.even
  let v := d.odd
  have a : r d.topH=120*u 0*v 0+v 5 := by
    simp only [r,u,v,OcticFrame.even,OcticFrame.odd,OcticFrame.topH,map_add,map_mul,map_ofNat]
  have b : r d.topT=u 0*v 4+20*(u 0)^3*v 3+v 0*u 3 := by
    simp only [r,u,v,OcticFrame.even,OcticFrame.odd,OcticFrame.topT,map_add,map_mul,map_pow,map_ofNat]
  have norm (x f s y g t P Q : secondK q) (ax : Axes x f s y g t (v 5) P Q)
      (hH : r d.topH=H x y (v 5)) (hT : r d.topT=T y P Q)
      (pair : f*g=u 1*v 1) (sum : x*g+y*f=u 0*v 1+v 0*u 1) :
      d.Chart x f s y g t P Q := by
    refine ⟨ax,hH,hT,pair,sum,?_⟩
    rcases h.unit_head with ⟨_,z,c⟩|⟨X,_,k,l⟩
    · exact Or.inr ⟨hH.symm.trans z,by rw [←hT];exact c⟩
    refine Or.inl ⟨r X,?_,?_⟩
    · rw [←hH]
      exact k
    rw [map_one] at l
    rw [←hH,←hT]
    change -r d.topH*((r X)^2+6*1*r X+6*1^2)/6+2*u 1*v 1/3-
      (r X+2*1)*r d.topT=0 at l
    linear_combination l+2*pair/3
  have active : v 0≠0 ∨ v 1≠0 ∨ v 2≠0 ∨ v 3≠0 ∨ v 4≠0 := h.active ho
  by_cases q0 : u 3=0
  · have first : u 0≠0 ∨ u 1≠0 ∨ u 2≠0 := by
      by_contra! bad
      obtain ⟨e,f,g⟩ := bad
      obtain ⟨j,k⟩ := h.liveA
      apply k
      change u j=0
      fin_cases j <;> assumption
    refine Or.inr ⟨q0,norm _ _ _ _ _ _ _ _ ⟨first,?_,h.separate⟩ ?_ ?_ (mul_comm _ _) (add_comm _ _)⟩
    · rcases active with k|k|k|k|k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))
    · rw [a,Octic.Residual.H]
      ring
    rw [b,Octic.Residual.T,q0]
    ring
  obtain ⟨p,l⟩ := h.disjoint q0
  change v 3=0 at p
  change v 4=0 at l
  have live : v 0≠0 ∨ v 1≠0 ∨ v 2≠0 := by
    simpa only [p,l,ne_eq,not_true_eq_false,or_false] using active
  refine Or.inl ⟨p,l,norm _ _ _ _ _ _ _ _
    ⟨live,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr q0)))),zero_mul _⟩ a ?_ rfl rfl⟩
  rw [b,Octic.Residual.T,p,l]
  ring

#print axioms OcticFrame.even
#print axioms OcticFrame.odd
#print axioms OcticFrame.Chart
#print axioms OcticFrame.Valid.orient

end
end MultiplicationBudget.BReflection.Semilinear
