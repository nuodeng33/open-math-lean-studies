module

public import AResultant.Weighted

/-! A-QUADRIC-INFINITY §2. Two simultaneous linear relations imply a double factor. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

def combination (A : Matrix n n R) (p : n → R) (i : n) : R := ∑ j, p j • A i j

theorem unchanged (A : Matrix n n R) (u q : n → R) {a : n} (hq : q a = 0) :
    combination (A.updateCol a u) q = combination A q := by
  ext i
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = a
  · simp [h,hq]
  rw [updateCol_ne h]

omit [DecidableEq n] in
theorem factor_column (A : Matrix n n R) (p : n → R) (c : R)
    (h : ∀ i, c ∣ combination A p i) :
    ∃ u : n → R, combination A p = c • u := by
  choose u hu using h
  exact ⟨u,funext hu⟩

theorem double_factor (A : Matrix n n R) (c : R) {a b : n} (hab : a ≠ b)
    (p q : n → R) (hp : p a = 1) (hq : q b = 1) (hz : q a = 0)
    (h₀ : ∀ i, c ∣ combination A p i) (h₁ : ∀ i, c ∣ combination A q i) :
    c^2 ∣ A.det := by
  let B := A.updateCol a (combination A p)
  have he : (B.updateCol b (combination A q)).det = A.det := by
    rw [←unchanged A (combination A p) q hz]
    unfold B combination
    rw [det_updateCol_sum,det_updateCol_sum,hp,hq,one_smul,one_smul]
  obtain ⟨u,hu⟩ := factor_column A p c h₀
  obtain ⟨v,hv⟩ := factor_column A q c h₁
  rw [←he,show B = A.updateCol a (c • u) by rw [←hu],hv,det_updateCol_smul,
    updateCol_comm _ hab,det_updateCol_smul,←mul_assoc,←sq]
  exact dvd_mul_right _ _

end
end MultiplicationBudget.AResultant
