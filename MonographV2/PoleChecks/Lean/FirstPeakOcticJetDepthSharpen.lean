import FirstPeakOcticJetDepthTangent

/-! A control trial at each of the two unit directions bounds the coefficient of its response. The uniform bound for the third direction follows from the original monic section. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b x : K}

namespace Data
variable (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation)
include D hc

theorem probe_slope {s r : K} (hs : A.valuation s≤A.valuation a)
    (hr : A.valuation r≤A.valuation b) (i : Fin 7) :
    A.valuation (lift y (probe w s r) a b i)≤1 := by
  let v := A.valuation
  let W := probe w s r
  let m := D.basis
  have g : Basis A y W ρ a b := ⟨m.powers,m.sizes,m.ea,m.eb,m.ef,m.eg,hs,hr⟩
  have ez : η y W=0 := by rw [η,show W.x=0 from rfl,zero_mul]
  have h : v (η y W)≤v a*v b := by rw [ez,map_zero];exact zero_le
  have t := D.bound.fit
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  have u : v 1≤1 := (map_one _).le
  have dx : v (s/a)≤1 := by rw [map_div₀,div_le_one₀ m.sizes.up];exact hs
  have dy : v (r/b)≤1 := by rw [map_div₀,div_le_one₀ m.sizes.vp];exact hr
  let q := anchor y W a b
  have j : Integral A q := ⟨z,z,z,u,z,t.ia,t.iF,dx,t.ib,t.ig,dy,t.iN,t.iP,t.iQ,t.iL,t.iZ⟩
  have e (l : K) (hl : v l≤1) : v (main y W a b 0 1 l i)≤1 := by
    have b54 : v 54=1 := by simpa using hc.integer_unit 54 (by decide)
    have k := all_reference hc g D.model.center D.hd h u hl z u i
    rw [reference,ez,zero_div,mul_div_assoc] at k
    let c := roof (integralPoint q j) 1 (liftTo A l hl) 0 1 0 i
    have a0 : v (A.subtype c)≤1 := (A.valuation_le_one_iff _).mpr c.property
    unfold c at a0
    rw [roof_map,up,map_one,map_zero] at a0
    change v (roof q 1 l 0 1 0 i)≤1 at a0
    change v (54*main y W a b 0 1 l i-roof q 1 l 0 1 0 i)<1 at k
    have r0 := v.map_add_le k.le a0
    rw [sub_add_cancel,map_mul,b54,one_mul] at r0
    exact r0
  exact v.map_sub_le (e _ u) (e _ z)

theorem edge_le (i : Fin 7) :
    A.valuation (edge y w a b i a 0)≤1 ∧ A.valuation (edge y w a b i 0 b)≤1 := by
  have z (q : K) : A.valuation 0≤A.valuation q := by rw [map_zero];exact zero_le
  have u := D.probe_slope hc (s:=0) (r:=0) (z _) (z _) i
  exact ⟨A.valuation.map_sub_le (D.probe_slope hc (s:=a) (r:=0) le_rfl (z _) i) u,
    A.valuation.map_sub_le (D.probe_slope hc (s:=0) (r:=b) (z _) le_rfl i) u⟩

theorem deviation (i : Fin 7) {u : K} (hu : A.valuation u≤1) :
    let v := A.valuation
    v (bridge y w a b i u)≤max (v (w.s/a)) (max (v (w.r/b)) (v (η y w/(a*b)))) := by
  let v := A.valuation
  obtain ⟨x1,x2⟩ := D.edge_le hc i
  apply v.map_sub_le
  · apply v.map_add_le
    · rw [map_mul];exact (mul_le_of_le_one_right zero_le x1).trans (le_max_left _ _)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le x2).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hu).trans ((le_max_right _ _).trans (le_max_right _ _))

#print axioms probe_slope
#print axioms edge_le
#print axioms deviation
end Data
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Control both corrected lifts at the maximum of the three small scales and both entries multiplying the top deviation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b x : K}

namespace Data
variable (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation)
include D hc

theorem sharpen :
    let v := A.valuation
    let M := max (v (w.s/a)) (max (v (w.r/b)) (v (η y w/(a*b))))
    v (Slots.shift6 y w a)≤1 ∧ v (shift7 y w)≤1 ∧
    v (lift y w a b 4+(sixth y w a).c0)≤M ∧
    v (lift y w a b 6+(thirdLine y w a b).c0)≤M := by
  let v := A.valuation
  have co (i : ℕ) : v ((secV y w).coeff i)≤1 := (D.model.all_integral hc).2.1 i
  have t3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have t4 : v 4=1 := by simpa using hc.integer_unit 4 (by decide)
  have t8 : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
  have p : v (y.coeff 30)≤1 := (D.model.small 30).le
  have q : v (y.coeff 29)≤1 := (D.model.small 29).le
  have e (i : ℕ) : v (offset (secV y w) i)≤1 := by
    rw [offset,map_div₀,t3,div_one]
    exact v.map_sub_le (co _) (Six.times_bounded _ (co _) (co _))
  obtain ⟨g,h⟩ := tangent D.model.center D.even D.odd D.nonzero.1 D.nonzero.2.1
  dsimp only
  rw [g,h]
  refine ⟨?_,?_,D.deviation hc _ (Six.times_bounded _ D.basis.sizes.v.le (e 6)),
    D.deviation hc _ ?_⟩
  · rw [Slots.shift6,map_div₀,t3,div_one,map_mul,v.map_neg]
    exact (mul_le_of_le_one_left zero_le D.basis.sizes.u.le).trans (co _)
  · rw [shift7,map_div₀,t3,div_one]
    apply v.map_sub_le _ (co _)
    rw [map_div₀,t4,div_one]
    exact Six.times_bounded _ p (co _)
  rw [correction]
  apply v.map_sub_le (e _) _
  rw [map_div₀,t8,div_one]
  exact v.map_add_le (Six.times_bounded _ q (e _)) (Six.times_bounded _ p (e _))

#print axioms sharpen
end Data
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
