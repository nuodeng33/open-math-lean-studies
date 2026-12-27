import FirstPoleWideTop
import FirstPoleFree
import FirstPoleColumns
import FirstPeakCubeSlots

/-! The two polynomial divisions give the three top scalar equations and the exact seven projected rows before any valuation comparison. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

open Peak
variable [CharZero K]

theorem original_top (z : AffineB.Labels K) :
    let w := origInput z
    let Y := AffineB.F z
    let T := sectionT Y w
    Top T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) w.t w.c w.s w.r ∧
    ∀ i : ℕ, 4 < i ∨ i=3 →
      cut (vOf Y T) i (Peak.main T (vOf Y T) (wOf Y T) (lOf Y T)
        (pOf Y T) (Y%ₘT) w.t w.c w.s w.r)=0 := by
  intro w Y T
  let W := wOf Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have low (j : ℕ) (hj : 8<j) :
      (Y %ₘ dFactor T W w.t w.c w.s w.r).coeff j = 0 := by
    change (Y%ₘsecD Y w).coeff j=0
    have orig : secD Y w = AffineB.twelfth z := (original_factors _).2
    rw [orig]
    exact low_remainder _ _ hj
  obtain ⟨a,b,c,m⟩ := SecondPole.three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r
  rw [low 11 (by decide)] at a
  rw [low 10 (by decide)] at b
  rw [low 9 (by decide)] at c
  refine ⟨⟨a,b,c⟩,?_⟩
  intro i hi
  have eq : Y%ₘsecD Y w=Peak.main T (vOf Y T) W (lOf Y T) (pOf Y T)
      (Y%ₘT) w.t w.c w.s w.r := m
  have orig : secD Y w=AffineB.twelfth z := (original_factors z).2
  rw [←eq,orig]
  exact cut_original z i hi

variable [Algebra PencilField K] {A : ValuationSubring K}

theorem bounded_section (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val)) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    Integral A.valuation (oddScale A.valuation x)
      T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) := by
  obtain ⟨_,t,v,p,k,l,o⟩ := scaled_divisions hc x ht
  exact ⟨t,v,k,l,p,o⟩

#print axioms original_top
#print axioms bounded_section
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
