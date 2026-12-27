import FirstPeakTenthVerticalEliminate
import FirstPeakTenthPhysical

/-! On the original tenth unit with small odd head and bounded quartic, the entire displacement is integral. The remaining direction descends to the given odd residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
namespace Vertical
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

theorem obstruction [CharZero (ResidueField A)] (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a=1) (hx : A.valuation w.x≤1)
    (ht : A.valuation w.t≤1) (hu : A.valuation w.u≤1) (hs : A.valuation w.s<1)
    (hr : A.valuation w.r<A.valuation o) (hp : A.valuation (entry Y w)<A.valuation o)
    (hc0 : 1<A.valuation w.c) (sg : 15*red A w.d^2-3*red A w.d+4≠0) : False := by
  let v := A.valuation
  let q := snapshot A w o
  let σ := red A (Y.coeff 29/o)
  let B := w.c*w.x
  let D := w.c*(w.u-2*w.t)
  have nz {x : K} (p : 1<v x) : x≠0 := v.pos_iff.mp (zero_lt_one.trans p)
  have small {x : K} (p : 1<v x) : v x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ p
  have delta := independent_head m h hc ha
  have h0 : v (entry Y w/o)<1 := by rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)];exact hp
  dsimp only at delta
  rw [(reads.of_lt h0).2] at delta
  have head : basis σ q := delta
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have one : v 1≤1 := (map_one v).le
  have run (a b l k e : K) := extract m h hc ha hx ht hu hs hr hp hc0
    (a:=a) (b:=b) (l:=l) (k:=k) (e:=e)
  have top : v B≤1 := by
    by_contra! big
    have p := run B⁻¹ 1 0 0 0 (small big).le one zero zero zero
      (inv_mul_cancel₀ (nz big)).symm (zero_mul _).symm (zero_mul _).symm
    rw [(reads.of_lt (small big)).2,red_zero,red_one] at p
    exact unbounded_product head rfl rfl rfl p
  have x0 : q.x=0 := by
    apply (red_vanish hx).mpr
    by_contra! unit
    have x := lt_mul_of_one_lt_left (zero_lt_one.trans_le unit) hc0
    exact top.not_gt ((unit.trans_lt x).trans_eq (map_mul v w.c w.x).symm)
  have bot : v D≤1 := by
    by_contra! big
    have m1 : v (D⁻¹*B)<1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le top).trans_lt (small big)
    have p := run 1 B D⁻¹ (D⁻¹*B) 1 one top (small big).le m1.le one
      (one_mul _).symm rfl (inv_mul_cancel₀ (nz big)).symm
    rw [red_one,(reads.of_lt (small big)).2,(reads.of_lt m1).2] at p
    exact unbounded_shift head rfl rfl rfl sg p
  have p := run 1 B 1 B D one top one top bot
    (one_mul _).symm (one_mul _).symm (one_mul _).symm
  rw [red_one] at p
  exact no_finite head rfl rfl rfl x0 p

#print axioms obstruction
end Vertical
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (ho : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1)

include hc hs ho h a b g t

theorem compact_unit : Compact A.valuation (inputAt (original K σ) ρ) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  apply (bounded hc hs ho h a b g t).2.2.2.2.mpr
  by_contra! pole
  obtain ⟨o,m⟩ := choose h hc b g
  have l := h.model hc
  obtain ⟨x,u,s,r,p,_,_⟩ := constant_case hc hs ho h a b g t pole
  have q0 := (pivot m l hc).1.symm
  exact Vertical.obstruction m l hc a x t u s (r.trans_eq q0) (p.trans_eq q0) pole
    (fixed hs ho a l.d).2

theorem reduced :
    ∃ (u : peakK q) (y : RowInput (peakK q)), Witness u y ∧ y.a=1 ∧
      (u≠0 ∨ y.b≠0 ∨ y.g≠0) :=
  finite_test hc hs h a ho b g t
    ((bounded hc hs ho h a b g t).2.2.2.2.mp (compact_unit hc hs ho h a b g t))

#print axioms compact_unit
#print axioms reduced
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
