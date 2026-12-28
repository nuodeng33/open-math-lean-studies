module

public import LogRank.GradeSkewBill

/-! At every allowed split the actual evaluation is recovered, including a possible empty left factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (A : X → Matrix (Key Z d) (Key Z d) ℝ)
    (S : ℝ) (x : X)

variable {γ : ℝ}

theorem read_weight (hw : RangeOK w G)
    (hA : ∀ i p, (A i).col p ∈ pos w G (γ • z) i)
    (i : X) (p a c : Key Z d) (hg : wt w a + wt w c ≤ G)
    (hl : a.val.length + c.val.length ≤ d) :
    let v := Jet.eval (addLetters w G z A S i - addLetters w G z A S x)
    Jet.read (low (next w G) G v) p (a,c) =
      (S * A i a p - S * A x a p) * Jet.eval (z i-z x) c := by
  have he (j : X) : A j (empty Z d) p = 0 :=
    ((pos_mem ..).mp (hA j p)).2
  intro v
  by_cases ha : a = empty Z d
  · subst a
    rw [he,he,mul_zero,sub_self,zero_mul]
    unfold Jet.read
    split
    · rename_i hc
      rw [low]
      split
      · unfold v
        rw [fresh_eval _ _ _ _ hc,Pi.sub_apply,addLetters,addLetters,
          low_eq w G _ (by rw [wt_nil]; omega),low_eq w G _ (by rw [wt_nil]; omega)]
        change (S * A i (empty Z d) p - S * A x (empty Z d) p) * _ = 0
        rw [he,he,mul_zero,sub_self,zero_mul]
      rfl
    rfl
  have hp : 1 ≤ a.val.length := Nat.pos_of_ne_zero (fun h => ha
    (Subtype.ext (List.length_eq_zero_iff.mp h)))
  have hc : c.val.length < d := by omega
  rw [Jet.read,ite_eq_left hc,low_eq _ _ _ (fresh_wt w G hc hw ha hg)]
  unfold v
  rw [fresh_eval _ _ _ _ hc,Pi.sub_apply,addLetters,addLetters,
    low_eq w G _ (by omega),low_eq w G _ (by omega)]
  rfl

end LogRank.Grade
