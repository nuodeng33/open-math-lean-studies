import LinePivot
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace LineCost
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Witness (C : Matrix ι ι ℝ) (a b : ℝ) : Prop :=
  C.det = a ∧ ∃ v : ι → ℝ, C *ᵥ v = (fun _ => 1) ∧ ∑ i, v i = b

def join (C : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks C 0 0 D

theorem together {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {a b d e : ℝ}
    (h : Witness C a b) (g : Witness D d e) :
    Witness (join C D) (a*d) (b+e) := by
  obtain ⟨ha,v,hv,hs⟩ := h
  obtain ⟨hd,w,hw,ht⟩ := g
  refine ⟨by rw [join,det_fromBlocks_zero₂₁,ha,hd],Sum.elim v w,?_,?_⟩
  · rw [join,fromBlocks_mulVec]
    change Sum.elim (C *ᵥ v + (0 : Matrix ι κ ℝ) *ᵥ w)
      ((0 : Matrix κ ι ℝ) *ᵥ v + D *ᵥ w) = _
    rw [hv,hw,zero_mulVec,zero_mulVec,add_zero,zero_add]
    funext i
    cases i <;> rfl
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) hs ht

def N1 : Matrix (Fin 1) (Fin 1) ℝ := !![-2]
def N2 : Matrix (Fin 2) (Fin 2) ℝ := !![-2,1; 1,-2]
def N3 : Matrix (Fin 3) (Fin 3) ℝ := !![-2,1,0; 1,-2,1; 0,1,-2]
def N4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2,1,0,0; 1,-2,1,0; 0,1,-2,1; 0,0,1,-2]

theorem single : Witness N1 (-2) (-1/2) := by
  refine ⟨by rw [det_unique]; rfl, ![-1/2],?_,?_⟩
  · funext i
    fin_cases i
    norm_num [N1,mulVec,dotProduct]
  · norm_num

theorem double : Witness N2 3 (-2) := by
  refine ⟨by norm_num [N2,det_fin_two], ![-1,-1],?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [N2,mulVec,dotProduct,Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem triple : Witness N3 (-4) (-5) := by
  refine ⟨by norm_num [N3,det_fin_three], ![-3/2,-2,-3/2],?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [N3,mulVec,dotProduct,Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem four : Witness N4 5 (-10) := by
  refine ⟨?_, ![-2,-3,-3,-2],?_,?_⟩
  · rw [det_succ_row_zero]
    norm_num [N4,Fin.sum_univ_succ,det_fin_three,submatrix_apply,Fin.succAbove]
  · funext i
    fin_cases i <;> norm_num [N4,mulVec,dotProduct,Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

end LineCost
