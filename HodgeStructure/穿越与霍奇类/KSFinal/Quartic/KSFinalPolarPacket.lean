import KSFinalEveryTensor
import KSFullMarked

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- One real frame meets all of the stated matrix tests at once. This
    theorem does not identify its period with an algebraic cycle. -/
theorem polarized_certificates (hd : 0<d) (p : Parameters d) :
    let x := X p
    let y := Y p
    let J := periodV ℝ d x y
    (∀ i, x i ∈ field4 ∧ y i ∈ field4) ∧
    (J * J = -1 ∧ ∃ P : QMat, KSEnergy.Polar J (base ℝ P)) ∧
    (∀ n, ∀ T : ArrayT ℚ n, action J (liftArray T)=0 ↔
      ∀ u v, vDot ℝ d u u=1 → vDot ℝ d v v=1 → vDot ℝ d u v=0 →
        action (periodV ℝ d u v) (liftArray T)=0) ∧
    (∀ B : QMat, typeTwo d x y B ↔
      ∃ a b : ℚ, B=a • actual.χ+b • (pos d*actual.χ)) ∧
    (∀ a b : ℚ, a • actual.χ+b • (pos d*actual.χ)=0 → a=0 ∧ b=0) ∧
    (∀ ω ∈ generatedByTwo d x y, certificate ω=0) ∧
    (complexMat J = Jc d x y) ∧ Pure₄ (Jc d x y) (fibre ℂ).omega ∧ Pure₄ (Jc d x y) (zL ℂ) ∧ certificate observedQ=1 ∧
    certificate (zL ℚ)= -5632 ∧
    observedQ ∉ generatedByTwo d x y ∧ zL ℚ ∉ generatedByTwo d x y ∧
    (∀ e : ℚ, 0≤e → ((∃ A ∈ periodMaps d x y, euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e)) ∧
    (∃ U ∈ periodMaps d x y, ∃ V ∈ periodMaps d x y,
      wanted d = U * (measure Actual.χ Actual.skew observedQ + V)) := by
  obtain ⟨hx,hy,h⟩ := frame_norm p
  obtain ⟨a,b,_,c,e,f,g,i,j,k,m⟩ := separates_period hd p
  exact ⟨a,allPolar hd _ _ hx hy h,fun _ => universal_tensor hd p,
    type_iff hd.ne' h b,marked_independent hd.ne',f,cx_period _ _ _,c,e,g,i,j,k,
    fun r hr => (individual_risk hd p r hr).1,m⟩

end Quartic
end
end KSFinal
