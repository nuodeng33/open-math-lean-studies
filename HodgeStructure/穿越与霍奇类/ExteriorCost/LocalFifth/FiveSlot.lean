import FiveLocal

namespace LocalFifth

open scoped Matrix

abbrev X := Fin 6 → ℤ

abbrev Total := Fin 16 → ℤ

def put (x : X) : Total := sixᵀ.mulVec x

theorem put_form (x y : X) : put x ⬝ᵥ G.mulVec (put y) = x ⬝ᵥ K.mulVec y := by
  unfold put
  rw [Matrix.mulVec_transpose six x, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gram]

theorem value (x y : X) : x ⬝ᵥ K.mulVec y =
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 +
    x 4 * (y 5 - 2*y 4) + x 5 * (y 4 - 2*y 5) := by
  simp [K,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

def dual (x : X) : X := ![-x 0,0,-x 2,0,x 5-x 4,-x 4]

theorem doubled (x : X) :
    2*(put x ⬝ᵥ G.mulVec (put (dual x))) = -(put x ⬝ᵥ G.mulVec (put x)) := by
  rw [put_form,put_form,value,value]
  simp [dual]
  ring

theorem root (x : X) (hx : put x ⬝ᵥ G.mulVec (put x) = -2) :
    ∃ y : X, put x ⬝ᵥ G.mulVec (put y) = 1 := by
  refine ⟨dual x, ?_⟩
  have h := doubled x
  rw [hx] at h
  omega

theorem put_injective : Function.Injective put := by
  intro x y h
  have eq : K.mulVec x = K.mulVec y := by
    rw [← gram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec y]
    exact congrArg _ h
  have e₀ := congrFun eq 0
  have e₁ := congrFun eq 1
  have e₂ := congrFun eq 2
  have e₃ := congrFun eq 3
  have e₄ := congrFun eq 4
  have e₅ := congrFun eq 5
  simp [K,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at e₀ e₁ e₂ e₃ e₄ e₅
  funext i
  fin_cases i <;> simp <;> omega

end LocalFifth
