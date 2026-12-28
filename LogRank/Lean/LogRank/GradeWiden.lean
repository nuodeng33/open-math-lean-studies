module

public import LogRank.GradeTranslate
public import LogRank.SkewCut

/-! Retain all old letters. Activate a fresh letter only within the weight budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (A : X → Matrix (Key Z d) (Key Z d) ℝ)
    (S : ℝ) (x : X)

def addLetters (i : X) : W Z d → ℝ
  | .inl a => z i a
  | .inr (p,a) => S * low w G ((A i).col p) a

theorem fresh_wt {p a c : Key Z d} (hc : c.val.length < d)
    (hw : RangeOK w G) (ha : a ≠ empty Z d) (ht : wt w a + wt w c ≤ G) :
    wt (next w G) (fresh (p,a,c)) ≤ G := by
  rw [wt,fresh_val (p,a,c) hc,List.map_cons,List.sum_cons]
  change min G (max 1 (wt w a)) + wt (next w G) (old c) ≤ G
  rw [wt_old,max_eq_right (wt_nonempty hw ha)]
  exact (Nat.add_le_add_right (min_le_right _ _) _).trans ht

variable [Fintype Z]

theorem addLetters_bound (ha : Angle.mass (A x) ≤ 1) :
    let u := addLetters w G z A S x
    u ⬝ᵥ u ≤ z x ⬝ᵥ z x + S^2 := by
  dsimp only
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [dotProduct,addLetters,← sq,mul_pow,← Finset.mul_sum]
  apply add_le_add le_rfl
  apply mul_le_of_le_one_right (sq_nonneg S)
  rw [← Angle.mass_trans, Angle.mass_sum] at ha
  apply le_trans _ ha
  apply sum_le_sum
  intro p _
  simpa only [dotProduct,← sq,Matrix.col,transpose_apply] using low_short w G ((A x).col p)

theorem addLetters_eval (i : X) :
    (J Z d)ᵀ *ᵥ Jet.eval (addLetters w G z A S i - addLetters w G z A S x) =
      Jet.eval (z i - z x) := by
  rw [J_eval]
  rfl

theorem addLetters_space {v : Key (W Z d) d → ℝ}
    (hv : v ∈ space (addLetters w G z A S) x) : (J Z d)ᵀ *ᵥ v ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [addLetters_eval]
    exact eval_mem _ _ _
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [mulVec_add]
    exact Submodule.add_mem _ ha hb
  | smul c v _ h =>
    rw [mulVec_smul]
    exact Submodule.smul_mem _ c h

theorem addLetters_pos {v : Key (W Z d) d → ℝ}
    (hv : v ∈ pos (next w G) G (addLetters w G z A S) x) :
    (J Z d)ᵀ *ᵥ v ∈ pos w G z x := by
  obtain ⟨⟨u,hu,h⟩,h0⟩ := hv
  refine ⟨⟨_,addLetters_space w G z A S x hu,fun a ha => ?_⟩,by rw [J_read,old_empty,h0]⟩
  rw [J_read,J_read,h _ (by rwa [wt_old])]

end LogRank.Grade
