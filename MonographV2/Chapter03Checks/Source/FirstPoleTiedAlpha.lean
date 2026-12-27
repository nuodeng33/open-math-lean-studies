import FirstPoleTiedPoleDet
import FirstPoleTiedPoleEval
import FirstPoleTiedCriterion

/-! A unit away from the distinguished odd coordinate would force two incompatible residue equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Away
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000
open Sparse

variable {K : Type} [Field K] [CharP K 31]

theorem top_parts (j : Fin 11) : face ⟨false,false,false,true⟩ j=part (cDeg j) j := by
  apply List.filter_congr
  intro t ht
  have le : t.e 8≤cDeg j := (terms_valid j t ht).2.2.2.2
  have iff : cDeg j-t.e 8=0 ↔ t.e 8=cDeg j := by omega
  simp [keep,iff]

theorem cancel_limit (w : Fin 11 → K) (a : w 0=1) (b : w 1=0)
    (g : w 4≠0) (x : w 5=0) (hw : w 8=1)
    (head : ∀ j,evalTerms (face ⟨false,false,false,true⟩ j) w=0)
    (obs : obstruction w=0) : False := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have z (j : Fin 11) : fragment 1 1 w (cDeg j) j=0 := by
    rw [fragment_plain,←top_parts]
    exact head j
  have h0 : fragment 1 1 w 0 0=0 := z 0
  have h5 : fragment 1 1 w 1 5=0 := z 5
  have h6 : fragment 1 1 w 1 6=0 := z 6
  rw [coeff00,a,b,x] at h0
  rw [coeff51 w hw] at h5
  rw [coeff61 w hw,b] at h6
  have f : w 3=0 := by
    have ef : w 3*w 4=0 := by linear_combination 27*h0-47*w 3*w 4*hp
    exact (mul_eq_zero.mp ef).resolve_right g
  have hs : w 9=0 := by linear_combination 9*h5-47*w 9*hp
  have hr : w 10=0 := by linear_combination 9*h6-47*w 10*hp
  have m := match_valid w a b f x hw hs hr
  have h8 : fragment 1 1 w 1 8=0 := z 8
  have h9 : fragment 1 1 w 1 9=0 := z 9
  have h10 : fragment 1 1 w 1 10=0 := z 10
  rw [projS8 w m] at h8
  rw [projS9 w m] at h9
  rw [projS10 w m] at h10
  have hn : fragment 1 1 w 0 4≠0 := by
    intro h4
    rw [projI4 w m] at h4
    apply pow_ne_zero 3 g
    linear_combination 19*(3*h4-w 4*h8)-11*w 4^3*hp
  have q : 30*w 2^2-50*w 2-3=0 := by
    have e : w 4*(30*w 2^2-50*w 2-3)=0 := by
      linear_combination 29*(h10-3*h9)-101*w 4*(30*w 2^2-50*w 2-3)*hp
    exact (mul_eq_zero.mp e).resolve_left g
  rw [obstruction,b,mul_zero,zero_mul,add_zero] at obs
  have h := (mul_eq_zero.mp obs).resolve_left hn
  rw [wedge,projM9 w m,projM10 w m,projX9 w m,projX10 w m] at h
  have e : w 4^2*(5-6*w 2)=0 := by
    linear_combination -h+1411*w 4^2*(5-6*w 2)*hp
  have l := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 g)
  apply one_ne_zero (α:=K)
  linear_combination 13*((30*w 2-25)*l+6*q)+60*hp

open IsLocalRing
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation E Γ} {z : Fin 11 → E} {R S : E} [CharP (ResidueField V.valuationSubring) 31]

theorem main_unit (units : TiedBig.Units) (p : Chart V false false R S z)
    (a : z 0=1) (o : ∃ j,V (z (oddIdx j))=1) : V (z 1)=1 := by
  by_contra h
  have b : V (z 1)<1 := lt_of_le_of_ne (p.bound 1 (by decide) (by decide)) h
  obtain ⟨g,x,u,c⟩ := odd_unit_away units p a b o
  have gy : picture V z 4≠0 := by
    rw [picture_at _ _ (by decide) (by decide)]
    exact ground_ne V g
  have hu : hasPole V (z 7)=false := decide_eq_false (not_lt.mpr u)
  have hc : hasPole V (z 8)=true := decide_eq_true c
  have e := p.initial
  rw [hu,hc] at e
  exact cancel_limit (picture V z) (picture_one (by decide) (by decide) a)
    (picture_zero (by decide) (by decide) b) gy (picture_zero (by decide) (by decide) x)
    (pole_c hc) e (project p u c)

#print axioms top_parts
#print axioms cancel_limit
#print axioms main_unit
end
end MultiplicationBudget.BReflection.Balanced.Away
