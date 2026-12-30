import KSFullDifferential

namespace KSTorus
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N]

def fourDec : DecidableEq (Fin 4) := inferInstance

def array (q : Tensor ℝ N) : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => N → ℝ) ℝ where
  toFun X := read₄ q (X 0) (X 1) (X 2) (X 3)
  map_update_add' := by
    intro d
    have e : d = fourDec := Subsingleton.elim _ _
    subst d
    intro X i u v
    fin_cases i <;> simp [Function.update,read₄,add_mul,mul_add,sum_add_distrib]
  map_update_smul' := by
    intro d
    have e : d = fourDec := Subsingleton.elim _ _
    subst d
    intro X i a u
    fin_cases i <;> simp [Function.update,read₄,mul_sum] <;>
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
       sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_)))) <;> ring
  cont := by
    unfold read₄
    fun_prop

theorem skewRead {P : Mat ℝ N} (h : Pᵀ = -P) (x y : N → ℝ) :
    read₂ P x y = -read₂ P y x := by
  rw [read₂,read₂,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
      h,Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm]

theorem zeroRead {P : Mat ℝ N} (h : Pᵀ = -P) (x : N → ℝ) : read₂ P x x = 0 := by
  have e := skewRead h x x
  linarith

theorem squareAlternates {P : Mat ℝ N} (h : Pᵀ = -P)
    (v : Fin 4 → N → ℝ) (i j : Fin 4) (he : v i = v j) (hn : i ≠ j) :
    read₄ (sq4 P) (v 0) (v 1) (v 2) (v 3) = 0 := by
  rw [read₄_square]
  have a := skewRead h (v 0) (v 1)
  have b := skewRead h (v 0) (v 2)
  have c := skewRead h (v 0) (v 3)
  have d := skewRead h (v 1) (v 2)
  have e := skewRead h (v 1) (v 3)
  have f := skewRead h (v 2) (v 3)
  have which : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases which i with rfl|rfl|rfl|rfl <;>
    rcases which j with rfl|rfl|rfl|rfl <;>
    first | contradiction | (rw [he,zeroRead h]; simp only [a,b,c,d,e,f]; ring)

open KSFull

def formFour : ContinuousAlternatingMap ℝ (C → ℝ) ℝ (Fin 4) where
  toContinuousMultilinearMap := array (zL ℝ)
  map_eq_zero_of_eq' := by
    intro v i j he hn
    change read₄ (zL ℝ) _ _ _ _ = 0
    have u := read₄_sum (fun k => sq4 ((fibre ℝ).P k)) (fun k => ((fibre ℝ).ν k)⁻¹)
      (v 0) (v 1) (v 2) (v 3)
    change read₄ (fibre ℝ).omega (v 0) (v 1) (v 2) (v 3) = _ at u
    rw [overField,read₄_linear,u,
      squareAlternates (fibre ℝ).skew v i j he hn]
    have e (k : Axis) := squareAlternates ((fibre ℝ).skewP k) v i j he hn
    simp [e]

end
end KSTorus
