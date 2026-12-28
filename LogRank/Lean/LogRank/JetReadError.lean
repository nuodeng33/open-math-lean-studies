module

public import LogRank.JetReadEval

/-! Within the enlarged evaluation span the discrepancy of the two reads is old. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem bill_zero (S : ℝ) (p : Key Z d) : bill S 0 p = 0 := by
  rw [bill,read_zero,smul_zero,mulVec_zero]

theorem bill_add (S : ℝ) (u v : Key (W Z d) d → ℝ) (p : Key Z d) :
    bill S (u+v) p = bill S u p + bill S v p := by
  rw [bill,read_add,smul_add,mulVec_add]
  rfl

theorem bill_smul (S a : ℝ) (u : Key (W Z d) d → ℝ) (p : Key Z d) :
    bill S (a • u) p = a • bill S u p := by
  rw [bill,read_smul,smul_comm,mulVec_smul]
  rfl

theorem bill_error (hS : 0 < S) (p : Key Z d) {u : Key (W Z d) d → ℝ}
    (hu : u ∈ space (widen z R S) x) :
    mix ((h z R x).col p) ((J Z d)ᵀ *ᵥ u) - bill S u p ∈ space z x := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact bill_eval_error z R x hS i p
  | zero =>
    rw [mulVec_zero,mix_zero',bill_zero,sub_zero]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [mulVec_add,mix_add',bill_add,add_sub_add_comm]
    exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    rw [mulVec_smul,mix_smul',bill_smul,← smul_sub]
    exact Submodule.smul_mem _ a hv

theorem residual_eq {v u : Key Z d → ℝ} (hv : v - u ∈ space z x) :
    v - E z x *ᵥ v = u - E z x *ᵥ u := by
  have ht := E_fix z x hv
  rw [mulVec_sub] at ht
  rw [← sub_eq_zero,sub_sub_sub_comm,ht,sub_self]

theorem append_residual (hS : 0 < S) (w : Key (W Z d) d → ℝ) (p : Key Z d) :
    let v := mix ((h z R x).col p) ((B z R S x)ᵀ *ᵥ w)
    let u := bill S (E (widen z R S) x *ᵥ w) p
    v - E z x *ᵥ v = u - E z x *ᵥ u := by
  dsimp only
  rw [B_trans]
  exact residual_eq z x (bill_error _ _ _ hS _ (E_mem _ _ _))

end LogRank.Jet
