import FirstPeakOcticJetSamples
import FirstPeakOcticJetOrientation
import FirstPeakOcticPairedReciprocal
import FirstPeakOcticRankAffine

/-! The constant of the octic quotient need not be integral. In the polar chart the projective point is recovered from the original eleven rows by interpolation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation)
    (m : Model A.valuation y w) (hd : w.d=1)
    (hx : A.valuation w.x≤1) (ht : A.valuation w.t≤1) (h0 : A.valuation w.c≤1)
include hc m hd hx ht h0

theorem dual_near (z : Basis A y w ρ a b) (pole : 1<A.valuation w.u) :
    Paired.Near A.valuation (Paired.dual (chart y w a b) w.u⁻¹) 1 1 := by
  have inv : A.valuation w.u⁻¹≤1 := by
    rw [map_inv₀]
    exact (inv_lt_one_of_one_lt₀ pole).le
  have nz := A.valuation.pos_iff.mp (zero_lt_one.trans pole)
  have l := samples hc z m hd hx ht h0 0 (by rw [map_zero];exact zero_le)
  have r := samples hc z m hd hx ht h0 1 (map_one _).le
  rw [chart,←Paired.dual_normalized]
  apply Paired.reduced _ (A.valuation.pos_iff.mp z.sizes.up)
    (A.valuation.pos_iff.mp z.sizes.vp)
  constructor
  · have q := l.r0
    have e : rowU y w 0 0=0 := stable m 0 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · rw [Paired.interpolate1]
    exact Paired.interpolate inv (interpolation m nz 1 (by decide)) l.r1 r.r1
  · rw [Paired.interpolate2]
    exact Paired.interpolate inv (interpolation m nz 2 (by decide)) l.r2 r.r2
  · rw [Paired.interpolate3]
    exact Paired.interpolate inv (interpolation m nz 3 (by decide)) l.r3 r.r3
  · have q := l.r4
    have e : rowU y w 0 4=0 := stable m 4 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r5
    have e : rowU y w 0 5=0 := stable m 5 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r6
    have e : rowU y w 0 6=0 := stable m 6 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r7
    have e : rowU y w 0 7=0 := stable m 7 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r8
    have e : rowU y w 0 8=0 := stable m 8 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r9
    have e : rowU y w 0 9=0 := stable m 9 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q
  · have q := l.r10
    have e : rowU y w 0 10=0 := stable m 10 (by decide)
    rw [e,zero_sub,A.valuation.map_neg] at q
    exact q

variable (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
include source p e
theorem projective [CharZero (ResidueField A)] :
    ∃ z : Paired.Point (ResidueField A), z.x=red A w.x ∧ z.t=red A w.t ∧
      z.c=red A w.c ∧ (z.v≠0 ∨ z.u≠0) ∧ (1<A.valuation w.u → z.v=0) ∧
      Oriented z ∧ Paired.Zero z := by
  have z := selected_basis e p
  rcases le_or_gt (A.valuation w.u) 1 with u|u
  · have k : Free A w := ⟨hx,ht,u,h0⟩
    refine ⟨reduce A (chart y w a b),rfl,rfl,rfl,.inl ?_,(fun h => False.elim (u.not_gt h)),active hc source p e k,
      principal_zero hc source z k m hd⟩
    change red A (1:K)≠0
    rw [red_one];exact one_ne_zero
  have k : Free A (atU w 0) := ⟨hx,ht,(by change A.valuation (0:K)≤1;rw [map_zero];exact zero_le),h0⟩
  have z0 := basis_at z 0
  have d := chart_bounds hc source z0 k
  have inv : A.valuation w.u⁻¹≤1 := by
    rw [map_inv₀]
    exact (inv_lt_one_of_one_lt₀ u).le
  let q := Paired.dual (chart y w a b) w.u⁻¹
  have t : Integral A q := ⟨d.ix,d.it,d.ic,inv,(map_one _).le,d.ia,d.iF,d.iS,d.ib,d.ig,d.ir,d.iN,d.iP,d.iQ,d.iL,d.iZ⟩
  refine ⟨reduce A q,rfl,rfl,rfl,.inr ?_,?_,?_,limit hc _ t (dual_near hc m hd hx ht h0 z u)⟩
  · change red A (1:K)≠0
    rw [red_one];exact one_ne_zero
  · intro _
    change red A w.u⁻¹=0
    exact (red_vanish inv).mpr (by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ u)
  have sel : Selected A y (atU w 0) ρ a b := e
  exact active (w := atU w 0) hc source p sel k

#print axioms dual_near
#print axioms projective
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! At every retained odd place with integral x, t and c in the octic chart, u is integral as well. Only the two affine rank tests with nonzero b, g and auxiliary column survive. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

theorem no_negative_three (q : FirstPlaces) (hf : Odd (firstInertia q)) (d : peakK q) :
    d^2+3≠0 := by
  intro e
  obtain ⟨hy,odd⟩ := odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2+3
  let x : Unit → peakK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_add,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    exact e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (peakY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_add,map_pow,map_ofNat,MvPolynomial.aeval_X] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (-3:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_neg,map_ofNat,←sq]
    linear_combination -r
  obtain ⟨j,hj⟩ := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have a : (0:ℚ)≤ -3 := hj.symm ▸ mul_self_nonneg j
  norm_num at a

theorem last_chart {K : Type} [Field K] [CharZero K] {z : Paired.Point K}
    (s : Paired.Zero z) (d : Oriented z) (n : z.v≠0 ∨ z.u≠0)
    (t0 : (3*z.t+3)^2≠30) (x0 : z.x^2+6*z.x+6≠0) (x1 : (2*z.x+3)^2+3≠0) :
    z.v≠0 ∧ Affine z.x z.t z.c := by
  rcases d with ⟨l,a⟩|⟨p,q,l,a⟩
  · obtain ⟨r,_,_,_,h⟩ := (Paired.direct s l).reduced n t0 x0 x1 a
    exact ⟨r,h⟩
  obtain ⟨r,_,_,_,h⟩ := (Paired.reflected s p q l).reduced n t0 x0 x1 a
  exact ⟨r,h⟩

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (e : Eighth A (original K σ) ρ)

include hs hf e in
theorem half_difference [CharZero (ResidueField A)]
    (hx : A.valuation (Peak.inputAt (original K σ) ρ).x≤1) :
    let r := red A (Peak.inputAt (original K σ) ρ).x
    r^2+6*r+6≠0 ∧ (2*r+3)^2+3≠0 := by
  let z := coordinate 5/coordinate 2
  let x := (Peak.inputAt (original K σ) ρ).x
  have d : ρ^4*σ (coordinate 2)=1 := (source_grade σ ρ 2).symm.trans e.d
  have a : x=ρ^4*σ (coordinate 5) := source_grade σ ρ 5
  have eq : σ z=x := by
    unfold z
    rw [map_div₀,a,div_eq_mul_inv,inv_eq_of_mul_eq_one_left d,mul_comm]
  have k : A.valuation (σ z)≤1 := by rw [eq];exact hx
  obtain ⟨u,hu⟩ := captures hs z k
  rw [eq] at hu
  change (red A x)^2+6*red A x+6≠0 ∧ (2*red A x+3)^2+3≠0
  constructor
  · intro v
    apply Force.no3 q hf (u+3)
    apply (restrictResidue hs).injective
    rw [map_pow,map_add,map_ofNat,hu]
    linear_combination v
  intro v
  apply no_negative_three q hf (2*u+3)
  apply (restrictResidue hs).injective
  rw [map_add,map_pow,map_add,map_mul,hu,map_ofNat,map_ofNat,map_zero]
  exact v

include hc hs hf e in
theorem finite (hq : retainedAway q)
    (hx : A.valuation (Peak.inputAt (original K σ) ρ).x≤1)
    (ht : A.valuation (Peak.inputAt (original K σ) ρ).t≤1)
    (h0 : A.valuation (Peak.inputAt (original K σ) ρ).c≤1) :
    let w := Peak.inputAt (original K σ) ρ
    A.valuation w.u≤1 ∧ Affine (red A w.x) (red A w.t) (red A w.c) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let h := e.passage
  obtain ⟨s,r⟩ := Octic.short hc hs hf h e.a e.b e.d e.f e.g ht
  have m := Force.choose hc hs hq hf e (z:=1) (.inl rfl)
    (by rw [one_mul];exact s) (by rw [one_mul];exact r)
  obtain ⟨a,b,t⟩ := amplitudes_at hc h m
  obtain ⟨z,xx,tt,cc,p,hu,o,k⟩ := projective hc (h.model hc) e.d hx ht h0 h.coefficient
    (Force.original_powers hc h) t
  obtain ⟨x0,x1⟩ := half_difference hs hf e hx
  have t0 := Octic.descend hs hf e.d ht
  obtain ⟨v,y⟩ := last_chart k o p (by rw [tt];exact t0)
    (by rw [xx];exact x0) (by rw [xx];exact x1)
  rw [xx,tt,cc] at y
  exact ⟨le_of_not_gt (fun a => v (hu a)),y⟩

#print axioms no_negative_three
#print axioms last_chart
#print axioms half_difference
#print axioms finite
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
