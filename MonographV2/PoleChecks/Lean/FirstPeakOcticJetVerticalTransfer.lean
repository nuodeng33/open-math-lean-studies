import FirstPeakOcticJetVerticalPolynomials
import FirstPeakOcticPairedTangentQ
import FirstPeakOcticJetVerticalRegularHigh

/-! At a pole of c the five transverse components have a common nonzero scale. Its normalized vector has at least one nonzero residual entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] {A : ValuationSubring K} {w : RowInput K}
    {a b z : K} {l : Velocity K}

structure Fits (A : ValuationSubring K) (l : Velocity K) : Prop where
  x : A.valuation l.x≤1
  u : A.valuation l.u≤1
  d : A.valuation l.d≤1
  s : A.valuation l.s≤1
  r : A.valuation l.r≤1

def direction (A : ValuationSubring K) (l : Velocity K) : Velocity (ResidueField A) :=
  ⟨red A l.x,red A l.u,red A l.d,red A l.s,red A l.r⟩

theorem pick (p : 1<A.valuation w.c) (x : A.valuation w.x<1)
    (u : A.valuation (w.u-2*w.t)<1) (s : A.valuation (w.s/a)<1) (r : A.valuation (w.r/b)<1)
    (na : a≠0) (nb : b≠0) :
    ∃ z l, z≠0 ∧ A.valuation z<1 ∧ Fits A l ∧ (direction A l).Visible ∧
      z*l.x=w.x ∧ 2*w.t+z*l.u=w.u ∧ z*l.d=w.c⁻¹ ∧ z*l.s*a=w.s ∧ z*l.r*b=w.r := by
  let v := A.valuation
  let c : Fin 5 → K := ![w.x,w.u-2*w.t,w.c⁻¹,w.s/a,w.r/b]
  have h (i : Fin 5) : v (c i)<1 := by
    fin_cases i
    · exact x
    · exact u
    · change v w.c⁻¹<1
      rw [map_inv₀];exact inv_lt_one_of_one_lt₀ p
    · exact s
    exact r
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => v (c j))
    Finset.univ_nonempty
  let z := c i
  have pz : 0<v z := (v.pos_iff.mpr (inv_ne_zero (v.pos_iff.mp
    (zero_lt_one.trans p)))).trans_le (m 2 (Finset.mem_univ _))
  have nz := v.pos_iff.mp pz
  have bnd (j : Fin 5) : v (c j/z)≤1 := by
    rw [map_div₀,div_le_one₀ pz]
    exact m j (Finset.mem_univ _)
  let l : Velocity K := ⟨c 0/z,c 1/z,c 2/z,c 3/z,c 4/z⟩
  have live : red A (c i/z)≠0 := by
    intro e
    have h0 := (red_vanish (bnd i)).mp e
    change v (z/z)<1 at h0
    rw [div_self nz,map_one] at h0
    exact lt_irrefl _ h0
  refine ⟨z,l,nz,h i,⟨bnd 0,bnd 1,bnd 2,bnd 3,bnd 4⟩,?_,mul_div_cancel₀ _ nz,?_,
    mul_div_cancel₀ _ nz,?_,?_⟩
  · have ex : ∃ j, red A (c j/z)≠0 := ⟨i,live⟩
    obtain ⟨j,f⟩ := ex
    fin_cases j
    · exact .inl f
    · exact .inr (.inl f)
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr (.inl f)))
    exact .inr (.inr (.inr (.inr f)))
  · change 2*w.t+z*((w.u-2*w.t)/z)=w.u
    rw [mul_div_cancel₀ _ nz]
    ring
  · change z*((w.s/a)/z)*a=w.s
    rw [mul_div_cancel₀ _ nz,div_mul_cancel₀ _ na]
  change z*((w.r/b)/z)*b=w.r
  rw [mul_div_cancel₀ _ nz,div_mul_cancel₀ _ nb]

theorem reduce_jump {q : Point K} (hq : Integral A q) (lq : Fits A l)
    (hz : A.valuation z<1) (h : ∀ i, A.valuation (jump q l z i)<1) :
    Tangent (reduce A q) (direction A l) := by
  let L : Velocity A := ⟨liftTo A l.x lq.x,liftTo A l.u lq.u,liftTo A l.d lq.d,
    liftTo A l.s lq.s,liftTo A l.r lq.r⟩
  have high : transport A.subtype L=l := rfl
  have low : transport (residue A) L=direction A l := by
    have e (x : K) (hx : A.valuation x≤1) : residue A (liftTo A x hx)=red A x :=
      (red_of (liftTo A x hx)).symm
    simp only [Paired.transport,L,direction,e]
  let Z := liftTo A z hz.le
  have j : residue A Z=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact hz
  intro i
  have e : residue A (jump (integralPoint q hq) L Z i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [jump_map,up,high]
    exact h i
  rw [jump_map,down,low,j] at e
  exact e

#print axioms pick
#print axioms reduce_jump
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Compare the exact compensated polynomial to its six principal quotients at every integral unit. Then specialize the divided expression at the actual common scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K} {w : RowInput K}
    {a b z ρ : K} {y : K[X]} {l : Velocity K}

omit [CharZero K] in
theorem controlled_slide (y : K[X]) (w : RowInput K) (na : a≠0) (nb : b≠0)
    (l : Velocity K) (z c : K) :
    controlled (pin y (scaled w a b l z) a b) c (2*w.t+z*l.u)=
      slide (pin y w a b) l z c := by
  simp only [controlled,Paired.atU,atC,pin,chart,Paired.normalized,principal,bare,
    slot,shift,Jet.atU,scaled,Paired.slide,Force.evenHead,Force.oddHead,
    mul_div_cancel_right₀ _ na,mul_div_cancel_right₀ _ nb]

variable [Algebra PencilField K] (hc : CenteredAtZero A.valuation) (f : Basis A y w ρ a b)
    (hd : w.d=1) (ht : A.valuation w.t≤1) (fit : Fits A l)

include hc f hd ht fit
theorem line_at (hy : Centered y 32) (hz : A.valuation z=1) (c : K) (h : A.valuation c≤1)
    (j : Fin 11) :
    A.valuation (line y (scaled w a b l z) c j/Paired.factor a b j-
      raw (slide (pin y w a b) l z c) j)<1 := by
  let v := A.valuation
  let W := scaled w a b l z
  have stable (m : K) (u : v m≤1) : v (z*m)≤1 := by
    rw [map_mul,hz,one_mul];exact u
  have g : Basis A y W ρ a b := by
    refine ⟨f.powers,f.sizes,f.ea,f.eb,f.ef,f.eg,?_,?_⟩
    · change v (z*l.s*a)≤v a
      rw [map_mul];exact mul_le_of_le_one_left zero_le (stable _ fit.s)
    change v (z*l.r*b)≤v b
    rw [map_mul];exact mul_le_of_le_one_left zero_le (stable _ fit.r)
  have u : v (2*w.t+z*l.u)≤1 := by
    apply v.map_add_le _ (stable _ fit.u)
    rw [map_mul,show v 2=1 by simpa using hc.integer_unit 2 (by decide),one_mul]
    exact ht
  have s := sample_error hc g hy hd (stable _ fit.x) ht h u j
  rw [←controlled_slide y w (v.pos_iff.mp f.sizes.up) (v.pos_iff.mp f.sizes.vp)]
  exact s

theorem extract_jump (m : Model A.valuation y w) (p : w.c≠0) (nz : z≠0) (hz : A.valuation z<1)
    (w0 : scaled w a b l z=w) (eq : z*l.d=w.c⁻¹) (i : Fin 6) :
    A.valuation (jump (pin y w a b) l z i)<1 := by
  let v := A.valuation
  let q := pin y w a b
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  rw [←main_eval]
  apply transverse v hc.integer_unit z nz hz.le
    (exactPoly y w a b l i) _ (exact_zero m.center w a b l i)
  · rw [exact_eval m.center,w0,eq,coupled_solution m p,mul_zero]
  intro n hn
  rw [exact_eval m.center,pairing,main_eval,jump_formula,←mul_sub,map_mul,
    show v 54=1 by simpa using hc.integer_unit 54 (by decide),one_mul]
  exact transport_estimate v (fun j => line y (scaled w a b l n) 0 j/Paired.factor a b j)
    (fun j => line y (scaled w a b l n) 1 j/Paired.factor a b j) q l n hn fit.d
    (line_at hc f hd ht fit m.center hn 0 zer)
    (line_at hc f hd ht fit m.center hn 1 (map_one _).le) i

#print axioms controlled_slide
#print axioms line_at
#print axioms extract_jump
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
