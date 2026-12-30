import KSFinalComplexFrame

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


theorem raw_entry :
    zL ℚ = (-5632:ℚ) • observedQ + (-1536:ℚ) • halfWedge actual.χ := by
  funext a b c e
  rw [overField]
  dsimp only
  rw [fibreOmega]
  have h : (fibre ℚ).χ = actual.χ := base_rat actual.χ
  rw [h]
  change -5632 * Rat.castHom ℚ (observedQ a b c e) +
      -1536 * sq4 actual.χ a b c e =
    -5632 * observedQ a b c e + -1536 * halfWedge actual.χ a b c e
  rw [show Rat.castHom ℚ (observedQ a b c e) = observedQ a b c e from Rat.cast_id _]
  rfl

theorem certificate_chi : certificate (halfWedge actual.χ) = 0 := by
  have hp : (0:ℚ) < 1 := by norm_num
  obtain ⟨p⟩ := parameters_exist hp
  have h := (frame_norm p).2.2
  apply certificate_zero hp.ne' h (one_period p hp)
  rw [products_eq]
  exact square_mem (chi_type h)

theorem certificate_raw : certificate (zL ℚ) = -5632 := by
  rw [raw_entry,map_add,map_smul,map_smul,certificate_observed,certificate_chi]
  norm_num

theorem raw_not_products (hd : d ≠ 0) (he : vDot ℝ d x y=0) (hc : complete d x y) :
    zL ℚ ∉ generatedByTwo d x y := by
  intro h
  have hz := certificate_zero hd he hc h
  rw [certificate_raw] at hz
  norm_num at hz

theorem real_entry (i j k l : KSFull.C) :
    ((zL ℚ i j k l):ℝ) = zL ℝ i j k l := by
  simp [zL]

theorem real_observed (i j k l : KSFull.C) :
    ((observedQ i j k l):ℝ) = (fibre ℝ).omega i j k l :=
  (fibreOmega ℝ i j k l).symm

theorem separates_period (hd : 0 < d) (p : Parameters d) :
    let J := periodV ℝ d (X p) (Y p)
    (∀ i, X p i ∈ field4 ∧ Y p i ∈ field4) ∧
    complete d (X p) (Y p) ∧
    (J*J = -1) ∧ Pure₄ (Jc d (X p) (Y p)) (fibre ℂ).omega ∧
    Pure₄ (Jc d (X p) (Y p)) (zL ℂ) ∧
    (∀ ω ∈ generatedByTwo d (X p) (Y p), certificate ω=0) ∧
    certificate observedQ=1 ∧ certificate (zL ℚ)= -5632 ∧
    observedQ ∉ generatedByTwo d (X p) (Y p) ∧ zL ℚ ∉ generatedByTwo d (X p) (Y p) ∧
    (∃ U ∈ periodMaps d (X p) (Y p), ∃ V ∈ periodMaps d (X p) (Y p),
      wanted d = U * (measure Actual.χ Actual.skew observedQ + V)) := by
  obtain ⟨hx,hy,he⟩ := frame_norm p
  have h₁ := (allFrames ℝ d (X p) (Y p) hx hy he).1
  obtain ⟨_,h₂,h₃⟩ := complex_weights hx hy he
  have hc := one_period p hd
  exact ⟨coordinates p,hc,h₁,h₂,h₃,fun _ h => certificate_zero hd.ne' he hc h,
    certificate_observed,certificate_raw,not_products hd.ne' he hc,
    raw_not_products hd.ne' he hc,(individual_risk hd p 0 le_rfl).2⟩

theorem exists_separation (hd : 0 < d) :
    ∃ x y : Fin 8 → ℝ, (∀ i, x i ∈ field4 ∧ y i ∈ field4) ∧
    vDot ℝ d x x = 1 ∧ vDot ℝ d y y = 1 ∧ vDot ℝ d x y = 0 ∧
    complete d x y ∧ Pure₄ (Jc d x y) (fibre ℂ).omega ∧
    Pure₄ (Jc d x y) (zL ℂ) ∧
    (∀ ω ∈ generatedByTwo d x y, certificate ω = 0) ∧
    certificate observedQ = 1 ∧ certificate (zL ℚ) = -5632 ∧
    observedQ ∉ generatedByTwo d x y ∧ zL ℚ ∉ generatedByTwo d x y := by
  obtain ⟨p⟩ := parameters_exist hd
  obtain ⟨a,b,_,c,e,f,g,h,i,j,_⟩ := separates_period hd p
  obtain ⟨hx,hy,hz⟩ := frame_norm p
  exact ⟨X p,Y p,a,hx,hy,hz,b,c,e,f,g,h,i,j⟩

end Quartic
end
end KSFinal
