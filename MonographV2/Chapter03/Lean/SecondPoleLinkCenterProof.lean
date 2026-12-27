import SecondPoleLinkResidue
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



def SecondMiddle.LowerRows (q : SecondActualPrime) (d : SecondMiddle q) : Prop :=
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
  (-η)*S/3-2*P*S*f*g/3+2*P^2*s*r=0 ∧
  -f+2*s=0 ∧ -g+2*r=0 ∧
  η/2-6*(a*g+b*f)-4*(a*r+b*s)-2*P*(f*r+g*s)-2*S*f*g/3-ρ d.J=0 ∧
  -8*a-3*P*s-2*S*f=0 ∧
  -8*b-3*P*r-2*S*g=0 ∧
  -8*a*b+n/3-9*P*(a*r+b*s)-4*P^2*s*r+
    S*(2*η/3-6*(a*g+b*f)-2*ρ d.J)-4*P*S*(f*r+g*s)/3+2*P*S*(Q₁*r+Q₂*s)/3=0

def SecondMiddle.Cubics (q : SecondActualPrime) (d : SecondMiddle q) : Prop :=
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let z := secondOriginalEvenRow
  ∀ X : secondDVR q, i X=d.μ*z.x → ρ d.S=1 →
    ∃ U : secondDVR q, i U=d.μ^2*z.u ∧
      -8*ρ (d.w 0)*(ρ X)^3+5*ρ (d.w 1)*(ρ X)^2/3+ρ (d.w 1)*ρ U-
        ρ (d.w 3)*(ρ X)^2/3-ρ X*ρ (d.w 2)=0 ∧
      -8*ρ (d.y 0)*(ρ X)^3+5*ρ (d.y 1)*(ρ X)^2/3+ρ (d.y 1)*ρ U-
        ρ (d.y 3)*(ρ X)^2/3-ρ X*ρ (d.y 2)=0

def SecondMiddle.AtCenter (q : SecondActualPrime) (d : SecondMiddle q) : Prop :=
  let ρ := IsLocalRing.residue (secondDVR q)
  let V := secondV q
  let z := secondOriginalEvenRow
  ρ d.S=1 ∧ ρ d.P= -4/3 ∧ d.μ=z.c/z.t^2 ∧
  (V z.t)^3=(V z.c)^2 ∧ V (3*z.t^3+4*z.c^2)<(V z.c)^2 ∧
  ρ (d.w 0)=0 ∧ ρ (d.y 0)=0 ∧ ρ (d.y 5)=0 ∧ ρ (d.y 4)≠0 ∧
  V (d.μ*z.x)<1 ∧ V (d.μ^2*z.u)<1 ∧
  ((ρ (d.y 3)=0 ∧ ρ (d.w 3)≠0 ∧ ρ (d.w 1)=0 ∧ ρ (d.w 2)=0 ∧
    ρ (d.y 1)≠0 ∧ ρ (d.y 2)=ρ (d.y 1)/2 ∧
    V d.A=V d.μ*V trueParam ∧ V d.B=(V d.μ)⁻¹) ∨
   (ρ (d.w 3)=0 ∧ ρ (d.y 3)≠0 ∧ ρ (d.y 1)=0 ∧ ρ (d.y 2)=0 ∧
    ρ (d.w 1)≠0 ∧ ρ (d.w 2)=ρ (d.w 1)/2 ∧
    V d.A=V (trueParam/d.μ) ∧ V d.B=V d.μ))

theorem second_middle_center (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1) (d : SecondMiddle q) (he : d.Normalized q)
    (hlo : d.LowerRows q) (hcub : d.Cubics q) : d.AtCenter q := by
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let V := secondV q
  let z := secondOriginalEvenRow
  let H := 120*ρ (d.w 0)*ρ (d.y 0)+ρ (d.y 4)
  have hJ := second_slope_residue q hq ha hd d he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc,hm,hlimit,hA,hB,hqr,htab,hx⟩ := he
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := hlo
  dsimp only at hJ
  rw [hJ] at h7 h10 hx
  let project := fun (X U : secondK q) =>
    middle_two_columns (ρ d.P) (ρ d.S)
      (ρ (d.w 0)) (ρ (d.y 0)) (ρ (d.w 1)) (ρ (d.y 1)) (ρ (d.w 2)) (ρ (d.y 2))
      (ρ (d.y 4)) (ρ (d.y 5)) H (ρ (d.w 3)) (ρ (d.y 3)) X U
      hc hA hB hqr rfl h4 h5 h6 (by linear_combination h7)
      h8 h9 (by linear_combination h10)
  rcases hx with ⟨_,h0,hη⟩|⟨X,hX,hη,hx⟩
  · obtain ⟨_,_,_,_,_,_,_,hn,hne,_⟩ :=
      project 0 0 (Or.inl ⟨h0,by linear_combination hη⟩)
    exact (hne (hn.trans h0)).elim
  have hs : ρ d.S=1 := by
    by_contra h
    exact h (project (ρ X) 0 (Or.inr ⟨hη,by linear_combination hx,fun e => (h e).elim⟩)).1
  obtain ⟨U,hU,hcub'⟩ := hcub X hX hs
  obtain ⟨_,hp,ha',hb',hη',hx',hu',_,hn,hor⟩ :=
    project (ρ X) (ρ U) (Or.inr ⟨hη,by linear_combination hx,fun _ => hcub'⟩)
  obtain ⟨heq,hlt⟩ := hlimit hs hp
  have small (t : secondDVR q) (ht : ρ t=0) : V (i t)<1 := by
    have hv : ∀ x, (∃ u, i u=x) ↔ V x≤1 := second_scalar_local_iff q
    exact lt_of_le_of_ne ((hv _).mp ⟨t,rfl⟩) fun h =>
      (residue_unit V i (primeToField_injective (secondIdeal q)) hv t).mpr h ht
  refine ⟨hs,hp,hm hs,heq,hlt,ha',hb',hη',hn,?_,?_,?_⟩
  · exact hX ▸ small X hx'
  · exact hU ▸ small U hu'
  rcases hor with ⟨h1,h2,h3,h4',h5',h6',_⟩|⟨h1,h2,h3,h4',h5',h6',_⟩
  · exact Or.inl ⟨h1,h2,h3,h4',h5',h6',(htab hn).1 h2⟩
  exact Or.inr ⟨h1,h2,h3,h4',h5',h6',(htab hn).2 h2⟩

#print axioms SecondMiddle.LowerRows
#print axioms SecondMiddle.Cubics
#print axioms SecondMiddle.AtCenter
#print axioms second_middle_center

end
end MultiplicationBudget.BReflection.Semilinear

