import FirstPoleTiedSlope
import FirstPoleTiedDropped

/-! Remove the unbounded constant by an identity before reduction. The factor at a=0 and b=1 is the unit −20. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 6600000


open IsLocalRing
variable {K F : Type} [CommRing K] [CommRing F]

def minor (w : Fin 11 → K) :=
  100*w 0^3-120*w 0*w 2-20*w 0*w 5-20*w 1^2

def combination (w : Fin 11 → K) :=
  minor w*fragment 1 1 w 0 4 + 40*w 0*(
    fragment 1 1 w 0 7+2*w 0*fragment 1 1 w 0 6+2*w 1*fragment 1 1 w 0 5+
    (w 0^2+2*w 2)*fragment 1 1 w 0 4)

theorem combination_map (φ : K →+* F) (w : Fin 11 → K) :
    φ (combination w)=combination (φ ∘ w) := by
  simp only [combination,minor,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,
    fragment_map,Function.comp_apply]

theorem combination_zero (w : Fin 11 → K) (hw : w 8=1) (c : K)
    (eq : ∀ j,fragment 1 1 w 0 j+c*fragment 1 1 w 1 j=0) :
    combination w=0 := by
  have r0 := eq 0
  have r4 := eq 4
  have r5 := eq 5
  have r6 := eq 6
  have r7 := eq 7
  rw [coeff00,coeff01,mul_zero,add_zero] at r0
  rw [coeff41 w hw] at r4
  rw [coeff51 w hw] at r5
  rw [coeff61 w hw] at r6
  rw [coeff71 w hw] at r7
  unfold combination minor
  linear_combination
    (100*w 0^3-120*w 0*w 2-20*w 0*w 5-20*w 1^2+40*w 0*(w 0^2+2*w 2))*r4+
    80*w 0*w 1*r5+80*w 0^2*r6+40*w 0*r7+40*w 0*c*r0

theorem restore_intercept [CharP K 31] (w : Fin 11 → K) (a : w 0=0) (b : w 1=1)
    (e : combination w=0) : evalTerms (withoutC 4) w=0 := by
  rw [combination,minor,a,b] at e
  have h : (31:K)=0 := CharP.cast_eq_zero K 31
  change evalTerms (part 0 4) w=0
  rw [←fragment_plain]
  linear_combination (-14)*e - 9*fragment 1 1 w 0 4*h

section
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation E Γ} {z : Fin 11 → E} {R S : E}

theorem Chart.exactMinor (p : Chart V false false R S z)
    (hu : V (z 7)≤1) (hc : 1<V (z 8)) :
    combination (picture V z)=0 := by
  have hr : R=1 := p.r
  have hs : S=1 := p.t
  subst R S
  have hz := combination_zero (affinePoint z)
    (c_unit ((map_ne_zero V).mp (zero_lt_one.trans hc).ne')) (z 8) (p.affine hc)
  let A := V.valuationSubring
  let w : Fin 11 → A := fun i => ⟨affinePoint z i,p.integral hu hc i⟩
  have l : combination w=0 := by
    apply A.subtype_injective
    rw [combination_map,map_zero]
    exact hz
  have f : picture V z=residue A ∘ w := by
    rw [picture_finite hu hc]
    exact funext fun i => ground_lift V (w i)
  rw [f,←combination_map,l,map_zero]

theorem mb_pole [CharP (ResidueField V.valuationSubring) 31]
    (p : Chart V false false R S z) (a : V (z 0)<1) (b : z 1=1)
    (hu : V (z 7)≤1) (hc : 1<V (z 8)) : False := by
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) a
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) b
  have f : hasPole V (z 7)=false := decide_eq_false (not_lt.mpr hu)
  have g : hasPole V (z 8)=true := decide_eq_true hc
  have hy := p.initial
  rw [f,g] at hy
  apply reject_mb01 (picture V z) y0 y1 (pole_c g)
  intro j
  by_cases e : j=4
  · subst j
    exact restore_intercept _ y0 y1 (p.exactMinor hu hc)
  rw [mbRows,ite_eq_right e]
  exact hy j
end

#print axioms combination_map
#print axioms combination_zero
#print axioms restore_intercept
#print axioms Chart.exactMinor
#print axioms mb_pole
end
end MultiplicationBudget.BReflection.Balanced
