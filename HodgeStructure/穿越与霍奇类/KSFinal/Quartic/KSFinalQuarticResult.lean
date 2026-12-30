import KSFinalQuarticRank

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def periodLetters (d : ℚ) (x y : Fin 8 → ℝ) : Set O :=
  {A | A=(Forms.adjoint Actual.χ Actual.skew).ρ ∨ A=(Forms.tr ℚ KSFull.C).smulRight 1 ∨
    ∃ z, intertwines ℝ d x y z.transpose ∧
      (A = LinearMap.mulLeft ℚ z ∨ A = LinearMap.mulRight ℚ z)}

def periodMaps (d : ℚ) (x y : Fin 8 → ℝ) := Algebra.adjoin ℚ (periodLetters d x y)

theorem maps_eq {x y : Fin 8 → ℝ} (h : complete d x y) :
    periodMaps d x y = background ℝ d := by
  unfold periodMaps background
  congr 1
  ext A
  simp only [periodLetters, allLetters,Set.mem_ofPred_eq,h _]

theorem degree_obstruction (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (hd : d ≠ 0) (x y : Fin 8 → ℝ) (hx : ∀ i, x i ∈ E) (hy : ∀ i, y i ∈ E)
    (h : complete d x y) : 4 ≤ Module.finrank ℚ E :=
  rank_obstruction E.toSubalgebra.toSubmodule hd x y hx hy h

theorem degree_four (hd : 0 < d) :
    (∃ E : IntermediateField ℚ ℝ, Module.finrank ℚ E = 4 ∧
      ∃ x y : Fin 8 → ℝ, (∀ i, x i ∈ E ∧ y i ∈ E) ∧
        vDot ℝ d x x = 1 ∧ vDot ℝ d y y = 1 ∧ vDot ℝ d x y = 0 ∧ complete d x y) ∧
    (∀ E : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ E],
      ∀ x y : Fin 8 → ℝ, (∀ i, x i ∈ E ∧ y i ∈ E) → complete d x y →
        4 ≤ Module.finrank ℚ E) := by
  obtain ⟨p⟩ := parameters_exist hd
  obtain ⟨a,b,c⟩ := frame_norm p
  refine ⟨⟨field4,field_degree,X p,Y p,coordinates p,a,b,c,one_period p hd⟩,?_⟩
  intro E _ x y h
  exact degree_obstruction E hd.ne' x y (fun i => (h i).1) (fun i => (h i).2)

theorem individual_risk (hd : 0 < d) (p : Parameters d) (e : ℚ) (he : 0 ≤ e) :
    ((∃ A ∈ periodMaps d (X p) (Y p), euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e) ∧
    (∃ U ∈ periodMaps d (X p) (Y p), ∃ V ∈ periodMaps d (X p) (Y p),
      wanted d = U * (Forms.measure Actual.χ Actual.skew observedQ + V)) := by
  rw [maps_eq (one_period p hd)]
  exact ⟨ordinary_threshold ℝ hd.ne' e he, (exact_original ℝ hd.ne').2⟩

end Quartic
end
end KSFinal
