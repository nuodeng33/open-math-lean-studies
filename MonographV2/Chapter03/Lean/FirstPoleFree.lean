import FirstPoleHigher
import FirstPoleDisplaced

/-! All the coefficients occurring in the three remainder rows obey
the same even and odd bounds. The odd bound includes the actual P₁₁. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def oddScale (v : Valuation K Γ) (x : AffineB.Fiber (target K dst₁)) :=
  let w := origInput x.val
  let Y := AffineB.F x.val
  max (max (v (parameter K)) (v w.b)) (max (v w.g) (v ((pOf Y (sectionT Y w)).coeff 11)))

theorem oddScale_pos (v : Valuation K Γ) (x : AffineB.Fiber (target K dst₁)) :
    0 < oddScale v x := by
  have ht := pos_of_ne_zero (v.ne_zero_iff.mpr (parameter_ne K))
  exact ht.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem scaled_divisions (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) :
    let Y := AffineB.F x.val
    let w := origInput x.val
    let T := sectionT Y w
    let g := parityGrade v (oddScale v x)
    oddScale v x ≤ 1 ∧ g.Good T ∧ g.Good (vOf Y T) ∧ g.Good (pOf Y T) ∧
      g.Good (wOf Y T) ∧ g.Good (lOf Y T) ∧ g.Good (Y%ₘT) := by
  let Y := AffineB.F x.val
  let w := origInput x.val
  let T := sectionT Y w
  let g := parityGrade v (oddScale v x)
  have hy := AffineB.F_top x.val
  have ht' : Centered T 12 := section_center Y w
  obtain ⟨a,b,d,f,hg⟩ := Cubic.source_integral hc x ht
  have e := (Cubic.integral_divisions (Cubic.integral_model hc x ht)).2.2.2.2.1 11
  have hscale : oddScale v x ≤ 1 := max_le (max_le hc.small.le b) (max_le hg e)
  have lam : v (parameter K) ≤ oddScale v x := (le_max_left _ _).trans (le_max_left _ _)
  have high : g.Good Y := target_grade v (oddScale v x) hc x lam
  have rat0 (q : ℚ) : g.pure 0 (algebraMap ℚ K q) := by
    have h := hc.bound (C (algebraMap ℚ (L 31) q))
    have eq : baseMap K (C (algebraMap ℚ (L 31) q)) = algebraMap ℚ K q :=
      DFunLike.congr_fun (Subsingleton.elim ((baseMap K).comp (C.comp (algebraMap ℚ (L 31))))
        (algebraMap ℚ K)) q
    rw [eq] at h
    exact ⟨h,fun he => False.elim (by omega)⟩
  have hT : g.Good T := from_p11 g rat0 hy high w
    ⟨a,fun he => False.elim (by omega)⟩
    ⟨b,fun _ => (le_max_right _ _).trans (le_max_left _ _)⟩
    ⟨d,fun he => False.elim (by omega)⟩
    ⟨f,fun he => False.elim (by omega)⟩
    ⟨hg,fun _ => (le_max_left _ _).trans (le_max_right _ _)⟩
    ⟨e,fun _ => (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨v0,p0,w0,l0⟩ := finite_high_graded_div g hy ht' high hT
  have rem := (g.good_div_mod Y T high hT ht'.monic (by rw [ht'.degree])).2
  exact ⟨hscale,hT,v0,p0,w0,l0,rem⟩

#print axioms oddScale_pos
#print axioms scaled_divisions
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
