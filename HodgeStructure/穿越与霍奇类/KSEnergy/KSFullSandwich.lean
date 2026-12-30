import KSFullOpen

namespace KSEnergy
open KSClifford
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N]

def Polar (J P : Mat ℝ N) :=
   Pᵀ = -P ∧ J*P + P*Jᵀ = 0 ∧ (P*Jᵀ).PosDef

theorem congruence (T G : Mat ℝ N) (x : N → ℝ) :
    x ⬝ᵥ ((Tᵀ * G * T) *ᵥ x) = (T *ᵥ x) ⬝ᵥ (G *ᵥ (T *ᵥ x)) := by
  rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,Matrix.mulVec_mulVec]

theorem weakPositive {G : Mat ℝ N} (g : metricPositive G) (x : N → ℝ) :
    0 ≤ x ⬝ᵥ (G *ᵥ x) := by
  by_cases e : x = 0
  · simp [e]
  exact (g x e).le

theorem signedPositive {H G T : Mat ℝ N} (g : metricPositive G) {d t : ℝ} (hd : 0 < d)
    (e : t • H = Tᵀ * G * T + d • G) :
    metricPositive H ∨ metricPositive (-H) := by
  have l (x : N → ℝ) (hx : x ≠ 0) : 0 < t * (x ⬝ᵥ (H *ᵥ x)) := by
    have a := congrArg (fun M : Mat ℝ N => x ⬝ᵥ (M *ᵥ x)) e
    simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Matrix.add_mulVec,
       dotProduct_add,congruence] at a
    rw [a]
    exact add_pos_of_nonneg_of_pos (weakPositive g _) (mul_pos hd (g x hx))
  rcases le_total 0 t with he|he
  · exact Or.inl fun x hx => pos_of_mul_pos_right (l x hx) he
  right
  intro x hx
  rw [Matrix.neg_mulVec,dotProduct_neg]
  exact pos_of_mul_pos_right (by rw [neg_mul_neg]; exact l x hx) (neg_nonneg.mpr he)

theorem inversePositive [DecidableEq N] {G H : Mat ℝ N} (g : metricPositive G)
    (h : Hᵀ=H) (e : G*H=1) : metricPositive H := by
  intro x hx
  have a : H *ᵥ x ≠ 0 := by
    intro z
    have r := congrArg (G *ᵥ ·) z
    rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec,Matrix.mulVec_zero] at r
    exact hx r
  have z := congruence H G x
  rw [Matrix.mul_assoc,e,mul_one,h] at z
  rw [z]
  exact g _ a

end
end KSEnergy
