import SecondPoleLinkPeakJetCore
import FirstPeakSixEntrance
import FirstPeakSixFiniteFirst

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakDirBase (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K] 
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

theorem PeakScale.at_unit (m : PeakScale A.valuation y w o)
    (x : K) (hx : A.valuation x≤1) (hn : red A (x/o)≠0) :
    A.valuation x=1 ∧ A.valuation o=1 := by
  have hp := zero_lt_one.trans_le m.big
  have e := unit_read (reads.of_le (m.bound hx)) hn
  rw [map_div₀,div_eq_one_iff_eq hp.ne'] at e
  have u := le_antisymm (e.ge.trans hx) m.big
  exact ⟨e.trans u,u⟩

omit [CharZero K] in
theorem peak_descent {x : K} (hx : A.valuation (x/o)≤1) (ho : A.valuation o=1)
    (he : red A (x/o)=0) : A.valuation x<1 := by
  have h := (red_vanish hx).mp he
  rwa [map_div₀,ho,div_one] at h

variable [Algebra PencilField K]

/-- In the finite quotient chart the winning odd quantity is the actual
target. The P₁₁ and r coordinates are small at its own scale. -/
theorem PeakData.six_regular (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : A.valuation w.x.fst≤1) :
    let v := A.valuation
    v (y 29).snd=1 ∧ v (5*w.b.snd-2*(y 29).snd)<1 ∧ v w.g.snd<1 ∧
      v (peakParam y w)<1 ∧ v w.r.snd<1 ∧ v w.d.fst<1 ∧ v w.s.fst<1 ∧ v w.t.fst<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := peak_scale_exists A.valuation y w
  have H := m.jet_limit h hc ha hf ht hk false w.x.fst hx rfl
  have hn : (peakResidual A w o).f≠0 := fun he=>((red_vanish hf.le).mp he).ne hf
  obtain ⟨u,b,g,p,r,d,s,t⟩ := Direction.Regular.classify H rfl hn (m.live h)
  have hs : A.valuation w.s.fst≤1 :=
    (h.even.low_integral hc ht (Or.inr (Or.inl hf))).1
  obtain ⟨hy,ho⟩ := m.at_unit _ h.second u
  refine ⟨hy,?_,peak_descent (m.bound h.g) ho g,peak_descent m.p ho p,
    peak_descent m.r ho r,(red_vanish h.d).mp d,(red_vanish hs).mp s,(red_vanish ht).mp t⟩
  have five : reads A (5:K) 5 := by
    have l := read_scalar (5:A)
    change reads A (A.subtype 5) (IsLocalRing.residue A 5) at l
    rw [map_ofNat,map_ofNat] at l
    exact l
  have e := (five.mul (reads.of_le (m.bound h.b))).sub (reads.of_le (m.bound h.second)).twice
  change 5*red A (w.b.snd/o)=2*red A ((y 29).snd/o) at b
  rw [b,sub_self] at e
  have f := (red_vanish e.1).mp e.2
  rwa [←mul_div_assoc,←mul_div_assoc,←sub_div,map_div₀,ho,div_one] at f

/-- In the reciprocal chart G is a unit and the scalar constant is
forced to the exceptional center. This does not assert that it lifts. -/
theorem PeakData.six_polar (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : 1<A.valuation w.x.fst) :
    let v := A.valuation
    v w.g.snd=1 ∧ v (y 29).snd<1 ∧ v w.b.snd<1 ∧
      v (peakParam y w)<1 ∧ v w.r.snd<1 ∧ v w.d.fst<1 ∧ v w.s.fst<1 ∧
      v w.t.fst<1 ∧ v (27*w.c.fst-2*w.f.fst^2)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := peak_scale_exists A.valuation y w
  have hx' := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  have he : A.valuation w.x.fst⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hx)).mpr hx
  have H := m.jet_limit h hc ha hf ht hk true w.x.fst⁻¹ he.le (inv_mul_cancel₀ hx')
  rw [(red_vanish he.le).mpr he] at H
  have hn : (peakResidual A w o).f≠0 := fun z=>((red_vanish hf.le).mp z).ne hf
  obtain ⟨g,u,b,p,r,d,s,t,c⟩ := Direction.Polar.classify H rfl hn (m.live h)
  have hs : A.valuation w.s.fst≤1 :=
    (h.even.low_integral hc ht (Or.inr (Or.inl hf))).1
  obtain ⟨hg,ho⟩ := m.at_unit _ h.g g
  refine ⟨hg,peak_descent (m.bound h.second) ho u,peak_descent (m.bound h.b) ho b,
    peak_descent m.p ho p,peak_descent m.r ho r,(red_vanish h.d).mp d,
    (red_vanish hs).mp s,(red_vanish ht).mp t,?_⟩
  have n : reads A (27:K) 27 := by
    have l := read_scalar (27:A)
    change reads A (A.subtype 27) (IsLocalRing.residue A 27) at l
    rw [map_ofNat,map_ofNat] at l
    exact l
  have f := reads.of_le hf.le
  have e := (n.mul (reads.of_le hk)).sub (f.mul f).twice
  change 27*red A w.c.fst=2*(red A w.f.fst)^2 at c
  rw [sq] at c
  rw [c,sub_self] at e
  rw [sq]
  exact (red_vanish e.1).mp e.2

#print axioms PeakScale.at_unit
#print axioms peak_descent
#print axioms PeakData.six_regular
#print axioms PeakData.six_polar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
