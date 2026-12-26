import Ch4.SixRows
import PairPrefix.Omega

/-! The eight-dimensional low product space used in the proof of
the six-coordinate lemma. Its exponents are exactly 0 through 6 and 8. -/
namespace MultiplicationBudget.SixRows
open Polynomial ABCCommon
noncomputable section

def lowProducts : Space ℝ :=
  Submodule.span ℝ {Y | ∃ F ∈ E, ∃ G ∈ E, Y = F*G}

lemma low_mul {F G : ℝ[X]} (hf : F ∈ E) (hg : G ∈ E) : F*G ∈ lowProducts :=
  Submodule.subset_span ⟨F,hf,G,hg,rfl⟩

lemma low_inclusion : E ≤ lowProducts := by
  intro F hF
  simpa using low_mul hF oneE

lemma low_three : X^3 ∈ lowProducts := by
  rw [show (X : ℝ[X])^3 = X^2*X by ring]
  exact low_mul x2E xE

lemma H_in_lowProducts (p : Base) : H p ∈ lowProducts :=
  lowProducts.add_mem (low_mul (L_mem p) (Lp_mem p)) (cMul _ low_three)

def eight (v : Fin 8 → ℝ) : ℝ[X] :=
  C (v 0) + C (v 1)*X + C (v 2)*X^2 + C (v 3)*X^3 + C (v 4)*X^4 +
    C (v 5)*X^5 + C (v 6)*X^6 + C (v 7)*X^8

def eightMap : (Fin 8 → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun := eight
  map_add' a b := by simp [eight];ring
  map_smul' c a := by simp [eight,smul_eq_C_mul];ring

theorem eight_read (v : Fin 8 → ℝ) (i : Fin 8) :
    (eight v).coeff (if i.val=7 then 8 else i.val) = v i := by
  fin_cases i <;> norm_num [eight,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem eight_injective : Function.Injective eightMap := by
  intro x y h
  change eight x = eight y at h
  funext i
  rw [←eight_read x i,←eight_read y i,h]

theorem lowProducts_eq : lowProducts = LinearMap.range eightMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,G,hG,rfl⟩
    obtain ⟨a,b,c,d,rfl⟩ := PairPrefix.low_form hF
    obtain ⟨e,f,g,k,rfl⟩ := PairPrefix.low_form hG
    refine ⟨![d*k,c*k+d*g,b*k+c*g+d*f,b*g+c*f,a*k+b*f+d*e,
      a*g+c*e,a*f+b*e,a*e],?_⟩
    simp [eightMap,eight,shiftRows]
    ring
  rintro _ ⟨v,rfl⟩
  change eight v ∈ lowProducts
  have h₅ : X^5 ∈ lowProducts := by
    rw [show (X : ℝ[X])^5 = X^4*X by ring]
    exact low_mul x4E xE
  have h₆ : X^6 ∈ lowProducts := by
    rw [show (X : ℝ[X])^6 = X^4*X^2 by ring]
    exact low_mul x4E x2E
  have h₈ : X^8 ∈ lowProducts := by
    rw [show (X : ℝ[X])^8 = X^4*X^4 by ring]
    exact low_mul x4E x4E
  unfold eight
  repeat' apply lowProducts.add_mem
  · exact const_mem (low_inclusion oneE) _
  · exact cMul _ (low_inclusion xE)
  · exact cMul _ (low_inclusion x2E)
  · exact cMul _ low_three
  · exact cMul _ (low_inclusion x4E)
  · exact cMul _ h₅
  · exact cMul _ h₆
  exact cMul _ h₈

theorem lowProducts_finrank : Module.finrank ℝ lowProducts = 8 := by
  rw [lowProducts_eq,LinearMap.finrank_range_of_inj eight_injective]
  simp

#print axioms lowProducts
#print axioms low_mul
#print axioms low_inclusion
#print axioms low_three
#print axioms H_in_lowProducts
#print axioms eight
#print axioms eightMap
#print axioms eight_read
#print axioms eight_injective
#print axioms lowProducts_eq
#print axioms lowProducts_finrank
end
end MultiplicationBudget.SixRows
