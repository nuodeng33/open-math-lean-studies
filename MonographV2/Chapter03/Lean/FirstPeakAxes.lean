import FirstPeakCubic
import FirstPeakMinors
import FirstPeakRead
import FirstPeakWeights

/-! The quotient variables become integral on the two axes as soon as t does. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source Head
variable {K : Type} [Field K] {A : ValuationSubring K}

namespace Model
variable [CharZero K] [Algebra PencilField K] {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include h hc

theorem axes [CharZero (ResidueField A)] (hs : A.valuation w.s≤1)
    (hr : A.valuation w.r≤1)
    (minor :
      let z := shadow A w 0 0 0 0
      let p := red A (entry Y w)
      let d := trial (X^32) z p
      c6 d*z.g-z.f*c5 d≠0 ∨ c5 d*(d.L.coeff 3-p)-z.g*c3 d≠0) :
    A.valuation w.x≤1 ∧ A.valuation w.u≤1 := by
  obtain ⟨a,b,c⟩ := h.lines hc hs hr
  obtain ⟨m,n,l,_⟩ := h.read_columns hc
  have u := (m 6).sub (n 2).twice
  have v := (m 5).sub (n 1).twice
  have t := (((m 5).sub (n 1)).twice.mul ((m 6).sub (n 2))).sub (m 3)
  have f := reads.of_le h.f
  have g := reads.of_le h.g
  have p := reads.of_le (h.p11 hc)
  rcases minor with e|e
  · exact a.bound b (unit_read ((u.mul g).sub (f.mul v)) e)
  exact b.bound c (unit_read ((v.mul ((l 3).sub p)).sub (g.mul t)) e)

theorem tenth_quotient (ha : w.a=1) (hb : A.valuation w.b<1)
    (hg : A.valuation w.g=1) (ht : A.valuation w.t≤1) :
    A.valuation w.s≤1 ∧ A.valuation w.r≤1 ∧ A.valuation w.x≤1 ∧ A.valuation w.u≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨hs,hr⟩ := h.low_integral hc ht (Or.inr (Or.inr hg))
  refine ⟨hs,hr,h.axes hc hs hr (Or.inl ?_)⟩
  apply Head.tenth
  · change red A w.a=1
    rw [ha,red_one]
  · exact (red_vanish h.b).mpr hb
  exact fun e => ((red_vanish h.g).mp e).ne hg

theorem ninth_quotient (ha : A.valuation w.a<1) (hb : w.b=1)
    (ht : A.valuation w.t≤1) :
    A.valuation w.s≤1 ∧ A.valuation w.r≤1 ∧ A.valuation w.x≤1 ∧ A.valuation w.u≤1 := by
  let _ : Algebra ℚ A := ringStructure hc
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨hs,hr⟩ := h.low_integral hc ht (Or.inl (by rw [hb,map_one]))
  refine ⟨hs,hr,h.axes hc hs hr ?_⟩
  apply Head.ninth _ _ rfl ((red_vanish h.a).mpr ha)
  · change red A w.b=1
    rw [hb,red_one]
  let p := liftTo A (entry Y w) (h.p11 hc)
  have e := h.reduced_slope p rfl
  rw [←red_of] at e
  exact e

#print axioms axes
#print axioms tenth_quotient
#print axioms ninth_quotient
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
