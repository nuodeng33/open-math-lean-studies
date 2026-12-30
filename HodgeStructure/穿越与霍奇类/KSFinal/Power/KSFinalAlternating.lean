import KSFinalCoordinates
import Mathlib.Tactic.FinCases

namespace KSFinal
noncomputable section

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

private def decFour : DecidableEq (Fin 4) := inferInstance

def halfCup (A : LinearMap.BilinForm K W) : (Fin 4 → W) →ₘₗ[K] K where
  toFun v := A (v 0) (v 1) * A (v 2) (v 3) - A (v 0) (v 2) * A (v 1) (v 3) +
    A (v 0) (v 3) * A (v 1) (v 2)
  map_update_add' := by
    intro D v i x y
    have hd : D = decFour := Subsingleton.elim _ _
    subst D
    unfold decFour
    fin_cases i <;> simp [Function.update,LinearMap.add_apply] <;> ring
  map_update_smul' := by
    intro D v i a x
    have hd : D = decFour := Subsingleton.elim _ _
    subst D
    unfold decFour
    fin_cases i <;> simp [Function.update,LinearMap.smul_apply] <;> ring

theorem halfCup_val (A : LinearMap.BilinForm K W) (v : Fin 4 → W) :
    halfCup A v = A (v 0) (v 1) * A (v 2) (v 3) - A (v 0) (v 2) * A (v 1) (v 3) +
      A (v 0) (v 3) * A (v 1) (v 2) := rfl

theorem vanishing_cup [Invertible (2:K)] (A : LinearMap.BilinForm K W)
    (h : ∀ x y, A x y = - A y x) (v : Fin 4 → W) {i j : Fin 4}
    (hij : v i = v j) (hne : i ≠ j) : halfCup A v = 0 := by
  have hd (x : W) : A x x = 0 := by
    have ht : (2:K) • A x x = 0 := by
      rw [two_smul]
      exact (congrArg (· + A x x) (h x x)).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp ht).resolve_left (Invertible.ne_zero _)
  rw [halfCup_val]
  have h10 := h (v 1) (v 0)
  have h20 := h (v 2) (v 0)
  have h21 := h (v 2) (v 1)
  have h31 := h (v 3) (v 1)
  have h32 := h (v 3) (v 2)
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    dsimp at hij
    rw [hij]
    simp only [hd,h10,h20,h21,h31,h32]
    ring

def squareAlternating [Invertible (2:K)] (A : LinearMap.BilinForm K W)
    (h : ∀ x y, A x y = - A y x) : W [⋀^Fin 4]→ₗ[K] K where
  toMultilinearMap := halfCup A
  map_eq_zero_of_eq' v _ _ hij hne := vanishing_cup A h v hij hne

end
end KSFinal
