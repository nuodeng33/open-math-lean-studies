module

public import LogRank.JetProducts

/-! The empty-word vector is the counit of the unshuffle and both algebra units. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem eval_zero (Z : Type) (d : ℕ) : eval (0 : Z → ℝ) = (one Z d) := by
  funext ⟨w,h⟩
  cases w with
  | nil => simp [eval,one,empty]
  | cons z w => simp [eval,one,empty]

theorem split_first_empty (w v : List Z) : splitSum w (hits [] v) = pin v w := by
  induction w generalizing v with
  | nil => simp [splitSum,hits,pin]
  | cons z w ih =>
    rw [splitSum,head_left_nil,zero_add,head_flip]
    cases v with
    | nil => simp [head_left_nil,pin]
    | cons x v =>
      rw [head_left_cons]
      have hs : splitSum w (hits v []) = pin v w := by
        rw [← ih v,← split_swap w (hits [] v)]
        apply split_congr
        intro a b _
        unfold hits
        split_ifs <;> grind
      rw [hs]
      unfold pin
      split_ifs <;> grind

open scoped Classical in
theorem cut_left (v w : Key Z d) :
    cut Z d (empty Z d,v) w = if w = v then 1 else 0 :=
  (split_first_empty _ _).trans (pin_entry _ _)

open scoped Classical in
theorem cut_right (v w : Key Z d) :
    cut Z d (v,empty Z d) w = if w = v then 1 else 0 :=
  (cut_swap _ _ _).trans (cut_left v w)

theorem cut_empty (x y : Key Z d) :
    cut Z d (x,y) (empty Z d) = one Z d x * one Z d y := by
  change hits x.val y.val [] [] = _
  rw [hits_pin,show [] = (empty Z d).val by rfl,pin_entry,pin_entry]
  unfold one
  split_ifs <;> grind

variable [Fintype Z]

theorem cut_one (Z : Type) [Fintype Z] (d : ℕ) :
    cut Z d *ᵥ one Z d = tens (one Z d) (one Z d) := by
  classical
  funext ⟨x,y⟩
  simp only [mulVec,dotProduct,one,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ite_true,tens,cut_empty]

theorem one_mix (p : Key Z d → ℝ) : mix (one Z d) p = p := by
  classical
  ext w
  simp [mix,mulVec,dotProduct,Fintype.sum_prod_type,tens,one,ite_mul,mul_ite,cut_left]

theorem mix_one (p : Key Z d → ℝ) : mix p (one Z d) = p :=
  (mix_comm _ _).trans (one_mix _)

end LogRank.Jet
