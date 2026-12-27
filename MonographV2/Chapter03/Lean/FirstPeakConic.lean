import FirstPeakLive
import FirstPeakWeights
import FirstPeakPlace
import FirstBalancedConic

/-! The two even-weight ratios lie in the original odd residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
def circle {K : Type} [Field K] (d x : K) :=
  let y := 5-6*d-3*x
  10*y*d+5*y*x-45*y+30*d^2+30*d*x-50*d+5*x^2-25*x-3

theorem on_circle {K : Type} [Field K] [CharZero K] (w : RowInput K) (p x : K)
    (ha : w.a=1) (hb : w.b≠0) (live : Live w p x)
    (hf : w.f=0) (hg : w.g=0) (hj : (trial (X^32) w p).J=p) :
    circle w.d x=0 := by
  obtain ⟨a,b,c⟩ := Head.main w p
  have ph := live.H
  have pn := live.N
  rw [a,ha] at ph
  rw [hj,ph] at pn
  rw [ph,pn,ha,hf,hg] at c
  rw [hj,ph,ha] at b
  have y : w.b^2=5-6*w.d-3*x := by
    have eq : (w.b^2-(5-6*w.d-3*x))*w.b=0 := by linear_combination b/20
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hb)
  have q : (10*w.b^2*w.d-45*w.b^2+30*w.d^2-50*w.d-3-10*x^2)*w.b=0 := by
    linear_combination -c/4
  have e := (mul_eq_zero.mp q).resolve_right hb
  dsimp only [circle]
  rw [←y]
  linear_combination e+5*x*y

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem weight_four (hs : supports A.valuation q σ)
    (ha : (inputAt (original K σ) ρ).a=1)
    (j : Fin 11) (hj : degree j=4)
    (hu : A.valuation (FreeRows.vec (inputAt (original K σ) ρ) j)≤1) :
    ∃ x, restrictResidue hs x=red A (FreeRows.vec (inputAt (original K σ) ρ) j) := by
  let z := coordinate j/(coordinate 0)^2
  have a : ρ^2*σ (coordinate 0)=1 := (source_grade σ ρ 0).symm.trans ha
  have e : σ z=FreeRows.vec (inputAt (original K σ) ρ) j := by
    unfold z
    rw [map_div₀,map_pow,source_grade σ ρ j,hj,div_eq_mul_inv,←inv_pow,inv_eq_of_mul_eq_one_left a]
    change σ (coordinate j)*(ρ^2)^2=ρ^4*σ (coordinate j)
    ring
  rw [←e] at hu ⊢
  exact captures hs z hu

theorem avoid_circle (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (ha : (inputAt (original K σ) ρ).a=1)
    (hd : A.valuation (inputAt (original K σ) ρ).d≤1)
    (hx : A.valuation (inputAt (original K σ) ρ).x≤1) :
    let w := inputAt (original K σ) ρ
    circle (red A w.d) (red A w.x)≠0 := by
  let w := inputAt (original K σ) ρ
  obtain ⟨d,u⟩ := weight_four hs ha 2 (by decide) hd
  obtain ⟨x,v⟩ := weight_four hs ha 5 (by decide) hx
  change restrictResidue hs d=red A w.d at u
  change restrictResidue hs x=red A w.x at v
  obtain ⟨ind,odd⟩ := odd_labels q hf
  dsimp only
  intro e
  apply Balanced.labels (peakY q) ind odd (5-6*d-3*x) d x rfl
  apply (restrictResidue hs).injective
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,u,v]
  exact e

#print axioms on_circle
#print axioms weight_four
#print axioms avoid_circle
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
