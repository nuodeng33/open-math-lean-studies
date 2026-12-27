import FirstPeakOcticJetReciprocalPhysical
import FirstPeakOcticPairedReciprocalScale

/-! The reciprocal branch has ten homogeneous small rows. The projective quotient pair is attained by an original point whose constant can have arbitrary valuation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]

omit [CharZero K] in
theorem factor_size (v : Valuation K Γ) (a b : K) (i : Fin 11) :
    v (Paired.factor a b i)=size (v a) (v b) i := by
  simp only [Paired.factor,size]
  split
  · rfl
  split
  · rfl
  exact map_mul v a b

structure Interior (v : Valuation K Γ) (q : Paired.Point K) (t J u d : K) : Prop where
  inv : v t<1
  κ : v J≤1
  small : v u≤1
  regular : v d≤1
  nonzero : v u=1 ∨ v d=1
  rows : ∀ i, i≠0 → v (flux q t J u d i)<1

def point (y : K[X]) (w : RowInput K) (a b : K) :=
  chart y {w with x:=0,u:=0} a b

omit [CharZero K] in
theorem strict {v : Valuation K Γ} {p j : K} (h : v (p*j)<v p) :
    v j<1 := by
  by_contra l
  rw [map_mul] at h
  exact h.not_ge (le_mul_of_one_le_right zero_le (not_lt.mp l))

variable [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (z : Basis A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (h0 : A.valuation w.c≤1)
    (pole : 1<A.valuation w.x)
include hc source z m hd ht h0 pole

theorem inverse_direction :
    ∃ u d, Interior A.valuation (point y w a b) w.x⁻¹ (η y w/(a*b)) u d := by
  let q := principal (bare y w)
  let v := A.valuation
  have nz := v.pos_iff.mp (zero_lt_one.trans pole)
  have inv : v w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have h := (transport hc source z m.center hd pole (congrFun m.solve 0)).1
  have step (s : K) (ks : v s≤1) (i : Fin 11) (hi : i≠0) :
      v (54*expressed y w (η y w/3) w.x⁻¹ s i-flux q w.x⁻¹ (η y w) s 1 i)<
        size (v a) (v b) i := by
    have j := transfer hc z m.center hd ht h0 h ks inv.le i hi
    rw [at_target y w nz] at j
    exact j
  obtain ⟨u,d,p,q0,t,row⟩ := realize v q y w (η y w/3) w.x⁻¹ (η y w) (ratio w) _ _
    (at_solution m nz) step
  refine ⟨u,d,inv,?_,p,q0,t,?_⟩
  · rw [map_div₀,map_mul,div_le_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact h
  intro i hi
  have k := row i hi
  have l := shrink q w.x⁻¹ (η y w) u d
    (v.pos_iff.mp z.sizes.up) (v.pos_iff.mp z.sizes.vp) i
  rw [l,←factor_size] at k
  change v (flux (Paired.normalized {q with x:=0,u:=0} a b) _ _ _ _ i)<1
  rw [omit_coordinates]
  exact strict k

#print axioms factor_size
#print axioms strict
#print axioms inverse_direction
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Move all ten rows through the valuation ring and reduce the scaled η coordinate. The quotient pair stays nonzero at infinity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] {A : ValuationSubring K}
    {q : Paired.Point K} {z J u d : K}

theorem read_flux (b : Integral A q) (h : Interior A.valuation q z J u d) :
    (red A u≠0 ∨ red A d≠0) ∧
      ∀ i, i≠0 → flux (reduce A q) 0 (red A J) (red A u) (red A d) i=0 := by
  have r (x : K) (hx : A.valuation x≤1) :
      residue A (liftTo A x hx)=red A x := (red_of _).symm
  constructor
  · rcases h.nonzero with a|a
    · exact .inl (fun e => a.ge.not_gt ((red_vanish h.small).mp e))
    exact .inr (fun e => a.ge.not_gt ((red_vanish h.regular).mp e))
  intro i hi
  let p := integralPoint q b
  let t := liftTo A z h.inv.le
  let j := liftTo A J h.κ
  let k := liftTo A u h.small
  let l := liftTo A d h.regular
  have e : residue A (flux p t j k l i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (flux p t j k l i))<1
    rw [flux_move]
    exact h.rows i hi
  rw [flux_move] at e
  unfold p t j k l at e
  rw [down,r,r,r,r,(red_vanish h.inv.le).mpr h.inv] at e
  exact e

def residueColumn (p : Paired.Point K) := 20*p.b^3*p.P+p.b*p.Q+20*p.a^3*p.L

theorem mixed_head (b : Integral A q) (z : A.valuation (120*q.a*q.b+q.n)<1) :
    120*(reduce A q).a*(reduce A q).b+(reduce A q).n=0 := by
  let x := integralPoint q b
  have e : residue A (120*x.a*x.b+x.n)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (120*x.a*x.b+x.n))<1
    rw [map_add,map_mul,map_mul,map_ofNat]
    exact z
  rw [map_add,map_mul,map_mul,map_ofNat] at e
  rw [←down q b]
  exact e

theorem mixed_column (b : Integral A q) (k : A.valuation J≤1)
    (z : A.valuation (J+6*residueColumn q)<1) :
    red A J= -6*residueColumn (reduce A q) := by
  let x := integralPoint q b
  let j := liftTo A J k
  let a := 20*x.b^3*x.P+x.b*x.Q+20*x.a^3*x.L
  have e : residue A (j+6*a)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (j+6*a))<1
    simp only [a,map_add,map_mul,map_pow,map_ofNat]
    exact z
  simp only [a,map_add,map_mul,map_pow,map_ofNat] at e
  rw [←down q b,←show residue A j=red A J from (red_of j).symm,neg_mul]
  exact eq_neg_of_add_eq_zero_left e

#print axioms read_flux
#print axioms mixed_head
#print axioms mixed_column
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The exact reciprocal initial system of an octic solution when the quartic and constant are bounded and x has a pole. The direction may be reflected. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K]

structure Boundary (q : Paired.Point K) (u d : K) : Prop where
  live : u≠0 ∨ d≠0
  mixed : 120*q.a*q.b+q.n=0
  rows : ∀ i, i≠0 → flux q 0 (-6*residueColumn q) u d i=0

variable [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}

omit [Algebra PencilField K] [CharZero K] in
theorem head_identity (y : K[X]) (w : RowInput K) (a b : K) :
    120*(point y w a b).a*(point y w a b).b+(point y w a b).n=
      Force.valueH y w/(a*b) := by
  unfold point chart Paired.normalized principal
  simp only [bare,Force.valueH,Force.evenHead,Force.oddHead]
  ring

omit [Algebra PencilField K] [CharZero K] in
theorem column_identity (y : K[X]) (w : RowInput K) (ha : a≠0) (hb : b≠0) :
    η y w/(a*b)+6*residueColumn (point y w a b)=
      (η y w+6*combo y w)/(a*b) := by
  simp only [residueColumn,point,chart,Paired.normalized,principal,bare,combo,column,
    Force.evenHead,Force.oddHead]
  field_simp
  ring

variable (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (h0 : A.valuation w.c≤1)
    (pole : 1<A.valuation w.x)

include hc source p e m hd ht h0 pole
theorem boundary :
    ∃ q : Paired.Point (ResidueField A), ∃ u d,
      q.t=red A w.t ∧ q.c=red A w.c ∧ Oriented q ∧ Boundary q u d := by
  have z := selected_basis e p
  obtain ⟨u,d,h⟩ := inverse_direction hc source z m hd ht h0 pole
  have z' : Basis A y {w with x:=0,u:=0} ρ a b :=
    ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have f : Free A {w with x:=0,u:=0} :=
    ⟨by change A.valuation (0:K)≤1;rw [map_zero];exact zero_le,ht,
      by change A.valuation (0:K)≤1;rw [map_zero];exact zero_le,h0⟩
  have q : Integral A (point y w a b) := chart_bounds hc source z' f
  obtain ⟨nonzero,rows⟩ := read_flux q h
  have e' : Selected A y {w with x:=0,u:=0} ρ a b := e
  obtain ⟨_,eq1,eq2⟩ := transport hc source z m.center hd pole (congrFun m.solve 0)
  refine ⟨reduce A (point y w a b),red A u,red A d,rfl,rfl,active hc source p e' f,nonzero,?_,?_⟩
  · apply mixed_head q
    rw [head_identity,map_div₀,map_mul,div_lt_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact eq1
  have k := mixed_column q h.κ (by
    rw [column_identity _ _ (A.valuation.pos_iff.mp z.sizes.up) (A.valuation.pos_iff.mp z.sizes.vp),
      map_div₀,map_mul,div_lt_one₀ (mul_pos z.sizes.up z.sizes.vp)]
    exact eq2)
  rw [k] at rows
  exact rows

#print axioms head_identity
#print axioms column_identity
#print axioms boundary
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
