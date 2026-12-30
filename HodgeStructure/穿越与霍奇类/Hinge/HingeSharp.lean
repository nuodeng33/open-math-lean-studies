import HingePlace

namespace Hinge

variable {I : Type*} [Fintype I]

def ends (u : I → ℕ) (z : I → ℤ) (L : ℕ) :=
  (∀ i, -(L:ℤ) ≤ z i ∧ z i + 2*u i ≤ L ∧ (z i-L)%2=0) ∧
  (∃ i, z i = -(L:ℤ) ∨ z i+2*u i=L)

def amount (L s : ℕ) := L + 2*((s+1-L)/2)

theorem valid (u : I → ℕ) (z : I → ℤ) {L l : ℕ} (e : ends u z L) :
    layout u z l ↔ (∑ i, u i) ≤ l ∧ L ≤ l ∧ l%2=L%2 := by
  rw [fit]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨i,f⟩ := e.2
    have w := e.1 i
    have y := h i
    exact ⟨s,by omega,by omega⟩
  · rintro ⟨s,b,r⟩
    refine ⟨s,?_⟩
    intro i
    have w := e.1 i
    omega

theorem exactBudget (u : I → ℕ) (z : I → ℤ) {L : ℕ} (e : ends u z L) (B : ℕ) :
    (∃ l ≤ B, layout u z l) ↔ amount L (∑ i, u i) ≤ B := by
  simp only [valid u z e]
  unfold amount
  constructor
  · rintro ⟨l,a,b,c,d⟩
    omega
  · intro h
    exact ⟨_,h,by omega,by omega,by omega⟩

theorem attain (u : I → ℕ) (z : I → ℤ) {L : ℕ} (e : ends u z L) :
    layout u z L ↔ (∑ i, u i) ≤ L := by
  simp [valid u z e]

theorem splitGap (m B : ℕ) :
    (∃ l ≤ B, layout (fun _ : Fin 2 => m) (fun _ => -(m:ℤ)) l) ↔
      2*m + m%2 ≤ B := by
  have e : ends (fun _ : Fin 2 => m) (fun _ => -(m:ℤ)) m := by
    refine ⟨?_,0,Or.inl rfl⟩
    intro i
    dsimp
    omega
  rw [exactBudget _ _ e]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,amount]
  omega

end Hinge
