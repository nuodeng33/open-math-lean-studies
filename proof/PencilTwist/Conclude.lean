module

public import PencilTwist.FinalPole
public import PencilTwist.Degree
public import PencilTwist.Parameters
public import PencilTwist.Descent

@[expose] public section

/-! The three successive odd-degree obstructions on independent labels,
followed by the true 31-coordinate family H. -/
namespace MultiplicationBudget.PencilTwist
open StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 22000
variable {I E : Type} [Field E] [CharZero E]

theorem noA {y : I → E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (i : I) : NoA (y i) := by
  intro c p l j x w hcp he
  apply descent hy ho i
  intro T _ _ _ _ _ _ t _ P ht hr
  exact comparison_A T P (labels_odd_anisotropic _ ht hr) c p l j x w hcp he

theorem A_ne {y : I → E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (i : I) (l j : E) :
    y i + 120*q l j ≠ 0 := by
  intro he
  apply noA hy ho i 1 0 l j 0 0 (Or.inl one_ne_zero)
  rw [he,zero_mul]
  simp [q]

theorem A_trivial {y : I → E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (i : I) (c p l j u v : E)
    (he : (y i + 120*q l j)*d c p = 36*q u v) :
    c = 0 ∧ p = 0 ∧ u = 0 ∧ v = 0 := by
  have hc : c = 0 := by
    by_contra h
    exact noA hy ho i c p l j u v (Or.inl h) he
  have hp : p = 0 := by
    by_contra h
    exact noA hy ho i c p l j u v (Or.inr h) he
  have hq : q u v = 0 := by
    apply (mul_eq_zero.mp (show 36*q u v = 0 by rw [← he,hc,hp]; simp [d])).resolve_left
    norm_num
  exact ⟨hc,hp,binary_two (labels_odd_anisotropic _ hy ho) u v hq⟩

theorem noB {y : I → E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (a b : I) (hab : a ≠ b) :
    NoB (y a) (y b) := by
  intro c p x w he
  apply descent hy ho b
  intro T _ _ _ _ _ _ t ht P hy' hr
  apply comparison_b T P (labels_odd_anisotropic _ hy' hr) (t ⟨a,hab⟩) c p x w
  rw [ht]
  exact he

theorem no_incidence {y : V E} (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) : ¬ Incidence y := by
  rintro ⟨c,p,l,j,x,w,he⟩
  apply descent hy ho 19
  intro T _ _ _ _ _ _ t ht P hy' hr
  have hA := noA hy' hr ⟨27,by decide⟩
  have hb := noB hy' hr ⟨28,by decide⟩ ⟨24,by decide⟩ (by decide)
  apply comparison_C T P (labels_odd_anisotropic _ hy' hr)
    (t ⟨28,by decide⟩) (t ⟨24,by decide⟩) (t ⟨27,by decide⟩) (t ⟨23,by decide⟩)
    (t ⟨25,by decide⟩) (t ⟨26,by decide⟩) (t ⟨21,by decide⟩) (t ⟨22,by decide⟩)
    hA hb c p l j x w
  simp only [ht]
  exact he

theorem generated_translate (y : V E) : generated (translate y (8:E)⁻¹) = generated y := by
  let z := translate y (8:E)⁻¹
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    let φ := (generated y).val.toRingHom
    have h := map_translate φ (inside y) (8:↥(generated y))⁻¹
    rw [map_inv₀,map_ofNat,show φ ∘ inside y = y from rfl] at h
    rw [←h]
    exact (translate (inside y) (8:↥(generated y))⁻¹ i).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    let φ := (generated z).val.toRingHom
    have h := map_restore φ (inside z) (8:↥(generated z))⁻¹
    rw [map_inv₀,map_ofNat,show φ ∘ inside z = z from rfl] at h
    have hz : restore z (8:E)⁻¹ = y := restore_translate y
    have hi := congrFun (h.trans hz) i
    exact hi ▸ (restore (inside z) (8:↥(generated z))⁻¹ i).property

theorem twisted_labels : labels twistFamily = twisted (vars 31) := by
  funext i
  exact (eval_under (AlgHom.id ℚ (L 31)) (twistFamily i)).trans (congrFun (eval_twist (vars 31)) i)

theorem positive_degrees : 0 < OrderedB.N ∧
    0 < Module.finrank (K actualG0Family) (L 31) ∧
    0 < Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31) := by
  let := target_finite originalFpoly originalF_independent
  let := target_finite actualG0Family actualG0_independent
  rw [← originalF_degree_eq_N]
  exact ⟨Module.finrank_pos,Module.finrank_pos,MF25.BQuarterTwist.actualH_degree_positive⟩

/-- The regular central degree of the mixed family is even. -/
theorem d00_even : Even (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)) := by
  rw [←twisted_degree]
  apply Nat.not_odd_iff_even.mp
  intro ho
  have hy := labels_independent twistFamily twist_independent
  have ht := translated_independent _ hy
  have he := incidence_centered (vars 31)
  rw [←twisted_labels] at he
  apply no_incidence ht _ he
  rw [generated_translate]
  exact ho

#print axioms noA
#print axioms A_ne
#print axioms A_trivial
#print axioms positive_degrees
#print axioms noB
#print axioms no_incidence
#print axioms generated_translate
#print axioms d00_even
end
end MultiplicationBudget.PencilTwist
