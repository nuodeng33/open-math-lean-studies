import KSFinalTensorPair

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- A single explicitly given real frame in a degree-four subfield
    detects all simultaneous rational infinitesimal tensor invariants.
    Every coordinate field realizing this property has degree at least four. -/
theorem optimal_field (hd : 0<d) :
    (Module.finrank ℚ field4 = 4 ∧
      let x := X (canonical hd)
      let y := Y (canonical hd)
      (∀ i, x i ∈ field4 ∧ y i ∈ field4) ∧
      vDot ℝ d x x = 1 ∧ vDot ℝ d y y = 1 ∧ vDot ℝ d x y = 0 ∧
      detectsAll d x y) ∧
    (∀ E : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ E],
      ∀ x y : Fin 8 → ℝ, (∀ i, x i ∈ E ∧ y i ∈ E) →
        vDot ℝ d x x = 1 → vDot ℝ d y y = 1 → vDot ℝ d x y = 0 →
        detectsAll d x y → 4 ≤ Module.finrank ℚ E) := by
  let p := canonical hd
  obtain ⟨a,b,c⟩ := frame_norm p
  refine ⟨⟨field_degree,coordinates p,a,b,c,fun _ => universal_tensor hd p⟩,?_⟩
  intro E _ x y h hx hy he hh
  exact degree_obstruction E hd.ne' x y (fun i => (h i).1) (fun i => (h i).2)
    (complete_of_all hx hy he hh)

/-- The four-form and its separating functional do not depend on d.
    The endomorphism algebra below uses just this one real period. -/
theorem single_period (hd : 0<d) :
    let x := X (canonical hd)
    let y := Y (canonical hd)
    let J := periodV ℝ d x y
    (∀ i, x i ∈ field4 ∧ y i ∈ field4) ∧
    (vDot ℝ d x x = 1 ∧ vDot ℝ d y y = 1 ∧ vDot ℝ d x y = 0) ∧
    (J*J = -1 ∧ ∃ P : QMat, KSEnergy.Polar J (base ℝ P)) ∧
    detectsAll d x y ∧
    (∀ B : QMat, typeTwo d x y B ↔
      ∃ a b : ℚ, B=a • actual.χ+b • (pos d*actual.χ)) ∧
    (∀ a b : ℚ, a • actual.χ+b • (pos d*actual.χ)=0 → a=0 ∧ b=0) ∧
    (∀ ω ∈ generatedByTwo d x y, certificate ω=0) ∧
    complexMat J = Jc d x y ∧
    Pure₄ (Jc d x y) (fibre ℂ).omega ∧ Pure₄ (Jc d x y) (zL ℂ) ∧
    certificate observedQ=1 ∧ certificate (zL ℚ)= -5632 ∧
    observedQ ∉ generatedByTwo d x y ∧ zL ℚ ∉ generatedByTwo d x y ∧
    (∀ e : ℚ, 0≤e → ((∃ A ∈ periodMaps d x y, euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e)) ∧
    (∃ U ∈ periodMaps d x y, ∃ V ∈ periodMaps d x y,
      wanted d = U * (measure Actual.χ Actual.skew observedQ + V)) := by
  obtain ⟨h,h'⟩ := polarized_certificates hd (canonical hd)
  exact ⟨h,frame_norm (canonical hd),h'⟩

end Quartic
end
end KSFinal
