import FirstPeakOcticJetVerticalTransfer
import FirstPeakOcticJetVerticalCenter
import FirstPeakOcticPairedTangentQ
import FirstPeakOcticJetFinite

/-! For every selected actual solution with integral quartic parameter, the independent constant is integral. Both auxiliary directions are used before testing the two sparse columns. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K]

theorem forbid {q : Point K} {l : Velocity K} (e : Paired.Closed q) (v : q.v=1)
    (orientation : Oriented q) (vis : l.Visible) (t : Tangent q l) : False := by
  have live : q.v≠0 ∨ q.u≠0 := .inl (v.trans_ne one_ne_zero)
  rcases orientation with ⟨h,g⟩|⟨p,q0,d,g⟩
  · have a := primary e live g h
    rcases mul_eq_zero.mp g.separated with p|r
    · exact t.exclude_Q vis a h v e p
    exact t.exclude_P vis a h v e r
  have j := opposite e p q0 d
  have a := primary j live g rfl
  exact (t.reflect p q0).exclude_P (Velocity.mirror_visible vis) a rfl v j rfl

variable [Algebra PencilField K] {A : ValuationSubring K} {w : RowInput K}
    {ρ a b : K} {y : K[X]}
theorem constant_integral (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) : A.valuation w.c≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  by_contra! cp
  obtain ⟨x,_,u,s,r,h⟩ := at_infinity hc source p e m hd ht cp
  let q := pin y w a b
  let Q := reduce A (Paired.atU q w.u 1)
  have f := selected_basis e p
  obtain ⟨z,l,nz,hz,fit,vis,lx,lu,ld,ls,lr⟩ :=
    pick cp x u s r (v.pos_iff.mp f.sizes.up) (v.pos_iff.mp f.sizes.vp)
  have back : scaled w a b l z=w := by simp only [scaled,lx,lu,ls,lr]
  have p0 := extract_jump hc f hd ht fit m (v.pos_iff.mp (zero_lt_one.trans cp)) nz hz back ld
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have j : Free A (slot w 0 0) := ⟨x.le,ht,zer,zer⟩
  have sel : Selected A y (slot w 0 0) ρ a b := e
  have orient : Oriented Q := active hc source p sel j
  have good : Integral A q := chart_bounds hc source (slot_basis f 0 0) j
  have d := reduce_jump good fit hz p0
  have t : Tangent Q (direction A l) := by
    intro i
    fin_cases i
    · exact d 0
    · exact d 1
    · exact d 2
    · exact d 3
    · exact d 4
    exact d 5
  exact forbid h (red_one A) orient vis t

#print axioms forbid
#print axioms constant_integral
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! On the integral quartic chart at the original normalized octic point, the half-difference and both constants are integral. Only the two nonzero affine tests remain. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare Residual IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem regular (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q)
    (ht : A.valuation (Peak.inputAt (original K σ) ρ).t≤1) :
    let w := Peak.inputAt (original K σ) ρ
    Free A w ∧ Affine (red A w.x) (red A w.t) (red A w.c) := by
  have h := e.passage
  obtain ⟨s,r⟩ := Octic.short hc hs hf h e.a e.b e.d e.f e.g ht
  have m := Force.choose hc hs hq hf e (z:=1) (.inl rfl)
    (by rw [one_mul];exact s) (by rw [one_mul];exact r)
  obtain ⟨a,b,t⟩ := amplitudes_at hc h m
  have c := PoleC.constant_integral hc h.coefficient (Force.original_powers hc h)
    t (h.model hc) e.d ht
  obtain ⟨x,u,k⟩ := integral_base hc hs hf e hq ht c
  exact ⟨⟨x,ht,u,c⟩,k⟩

#print axioms regular
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
