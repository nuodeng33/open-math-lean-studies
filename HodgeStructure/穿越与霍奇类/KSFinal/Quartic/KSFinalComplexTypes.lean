import KSFinalQuarticPeriod

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


open KSClifford.System

theorem complex_base_inj : Function.Injective complexMat := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun X : M ℂ => X i j) h)

theorem complex_transpose (A : M ℝ) :
    complexMat A.transpose = (complexMat A).transpose := rfl

theorem complex_type (d : ℚ) (x y : Fin 8 → ℝ) (A : QMat) :
    typeTwo d x y A ↔
      (base ℂ A).transpose = -base ℂ A ∧ D₂ (Jc d x y) (base ℂ A) = 0 := by
  unfold typeTwo
  have hs := (Actual.base_injective ℂ).eq_iff
    (a := A.transpose) (b := -A)
  have ht := complex_base_inj.eq_iff
    (a := D₂ (periodV ℝ d x y) (base ℝ A)) (b := 0)
  rw [← hs,← ht,change_transpose,map_neg,D₂,map_add,map_mul,map_mul,
      complex_transpose,cx_basis,cx_period,map_zero,D₂]

theorem cx_observation (a b c e : KSFull.C) :
    ((observedQ a b c e):ℂ) = (fibre ℂ).omega a b c e :=
  (fibreOmega ℂ a b c e).symm

theorem cx_raw (a b c e : KSFull.C) :
    ((zL ℚ a b c e):ℂ)=zL ℂ a b c e := by simp [zL]

theorem typed_separation (hd : 0<d) :
    let x := X (canonical hd)
    let y := Y (canonical hd)
    let J := complexMat (periodV ℝ d x y)
    Pure₄ J (fun i j k l => (observedQ i j k l:ℂ)) ∧
    Pure₄ J (fun i j k l => (zL ℚ i j k l:ℂ)) ∧
    (∀ ω ∈ generatedByTwo d x y, certificate ω=0) ∧
    (∀ A : QMat, typeTwo d x y A ↔
      (base ℂ A).transpose = -base ℂ A ∧ D₂ J (base ℂ A) = 0) ∧
    certificate observedQ=1 ∧ certificate (zL ℚ)= -5632 := by
  dsimp only
  rw [cx_period]
  obtain ⟨_,_,_,_,_,_,h,_,h1,h2,h3,h4,_⟩ := single_period hd
  refine ⟨?_,?_,h,complex_type _ _ _,h3,h4⟩
  · simpa only [cx_observation] using h1
  · simpa only [cx_raw] using h2

end Quartic
end
end KSFinal
