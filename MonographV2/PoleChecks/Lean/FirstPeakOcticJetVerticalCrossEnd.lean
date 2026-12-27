import FirstPeakOcticJetVerticalCrossBound

/-! Read the two high rows and the seven c-slopes in the residue field. The scaled signal is evaluated before enforcing the projective chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] {A : ValuationSubring K}
    {q : Paired.Point K} {x J u d c : K}

theorem high_read (b : Integral A q)
    (t : A.valuation x<1) (j : A.valuation J≤1)
    (k : A.valuation u≤1) (l : A.valuation d≤1) (i : Fin 11)
    (h : A.valuation (flux q x J u d i)<1) :
    flux (reduce A q) 0 (red A J) (red A u) (red A d) i=0 := by
  have r (z : K) (hz : A.valuation z≤1) :
      residue A (liftTo A z hz)=red A z := (red_of _).symm
  have e : residue A (flux (integralPoint q b) (liftTo A x t.le) (liftTo A J j)
      (liftTo A u k) (liftTo A d l) i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [flux_move]
    exact h
  rw [flux_move,down,r,r,r,r,(red_vanish t.le).mpr t] at e
  exact e

theorem low_read (b : Integral A q)
    (t : A.valuation x<1) (j : A.valuation J≤1)
    (s : A.valuation c<1) (i : Fin 11)
    (h : A.valuation (flux (atC q 1) x J 0 1 i+
      (c-1)*flux (atC q 0) x J 0 1 i)<1) :
    difference (reduce A q) 0 (red A J) i=0 := by
  let p := integralPoint q b
  let k := liftTo A x t.le
  let a := liftTo A J j
  let r := liftTo A c s.le
  have e : residue A (flux (atC p 1) k a 0 1 i+
      (r-1)*flux (atC p 0) k a 0 1 i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (flux (atC p 1) k a 0 1 i+
      (r-1)*flux (atC p 0) k a 0 1 i))<1
    rw [map_add,map_mul,map_sub,map_one,flux_move,flux_move,map_one,map_zero]
    have c0 : move A.subtype (atC p 0)=atC q 0 := by
      simp only [Paired.move,atC,map_zero]
      rfl
    have c1 : move A.subtype (atC p 1)=atC q 1 := by
      simp only [Paired.move,atC,map_one]
      rfl
    rw [c0,c1]
    exact h
  have one : move (residue A) (atC p 1)=atC (reduce A q) 1 := by
    rw [←down q b]
    simp only [p,Paired.move,atC,map_one]
  have zero : move (residue A) (atC p 0)=atC (reduce A q) 0 := by
    rw [←down q b]
    simp only [p,Paired.move,atC,map_zero]
  have k0 : residue A k=0 := (red_of k).symm.trans ((red_vanish t.le).mpr t)
  have r0 : residue A r=0 := (red_of r).symm.trans ((red_vanish s.le).mpr s)
  have aj : residue A a=red A J := (red_of a).symm
  simp only [map_add,map_mul,map_sub,map_one,flux_move,one,zero,k0,r0,aj,map_zero,
    zero_sub,neg_one_mul,←sub_eq_add_neg] at e
  exact e

#print axioms high_read
#print axioms low_read
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! In the octic case with bounded quartic the two free parameters x and c cannot both have poles. The proof never assumes integrality of the quotient constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired InverseX
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}

theorem impossible (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (pole : 1<A.valuation w.x) (cp : 1<A.valuation w.c) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let q := basePoint y w a b
  have z := selected_basis e p
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have z' : Basis A y {w with x:=0,u:=0,c:=0} ρ a b :=
    ⟨p,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have f : Free A {w with x:=0,u:=0,c:=0} := ⟨zer,ht,zer,zer⟩
  have qb : Integral A q := chart_bounds hc source z' f
  have e' : Selected A y {w with x:=0,u:=0,c:=0} ρ a b := e
  have act : Oriented (reduce A q) := active hc source p e' f
  obtain ⟨u,d,hu,hv,unit,h⟩ := reciprocal_high hc source z m hd ht pole
  have x : v w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have c : v w.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ cp
  obtain ⟨js,hs,eq⟩ := transport hc source z m.center hd pole (congrFun m.solve 0)
  have j : v (η y w/(a*b))≤1 := by
    rw [map_div₀,map_mul,div_le_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact js
  have j' : red A (η y w/(a*b))= -6*Paired.target (reduce A q) := by
    apply mixed_column qb j
    change v (η y w/(a*b)+6*residueColumn (point y w a b))<1
    rw [column_identity _ _ (v.pos_iff.mp z.sizes.up) (v.pos_iff.mp z.sizes.vp),map_div₀,
      map_mul,div_lt_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact eq
  have head : 120*(reduce A q).a*(reduce A q).b+(reduce A q).n=0 := by
    apply mixed_head qb
    change v (120*(point y w a b).a*(point y w a b).b+(point y w a b).n)<1
    rw [head_identity,map_div₀,map_mul,div_lt_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact hs
  have nz : red A u≠0 ∨ red A d≠0 := by
    rcases unit with a|a
    · exact .inl (fun e => a.ge.not_gt ((red_vanish hu).mp e))
    exact .inr (fun e => a.ge.not_gt ((red_vanish hv).mp e))
  have a1 := high_read qb x j hu hv 1 (h 1 (.inl rfl))
  have a2 := high_read qb x j hu hv 2 (h 2 (.inr rfl))
  rw [j'] at a1 a2
  have t : Cross (reduce A q) (red A u) (red A d) := by
    apply cross nz head a1 a2
    intro i hi
    rw [←j']
    exact low_read qb x j c i (reciprocal_low hc source z m hd ht pole cp i hi)
  rcases act with ⟨l,r⟩|⟨p,q,_,r⟩
  · exact t.impossible l r
  exact (t.reverse p q).impossible rfl r

#print axioms impossible
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
