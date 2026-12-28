module

public import LogRank.JetTranslation

/-! The scaled fresh symbols record the change of the probe between two anchors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem cut_read_congr {v w : Duo Z d → ℝ}
    (hh : ∀ k b : Key Z d, k.val.length + b.val.length ≤ d → v (k,b) = w (k,b)) :
    (cut Z d)ᵀ *ᵥ v = (cut Z d)ᵀ *ᵥ w := by
  funext a
  simp only [mulVec,dotProduct,transpose_apply]
  apply sum_congr rfl
  rintro ⟨k,b⟩ _
  by_cases he : k.val.length + b.val.length = a.val.length
  · rw [hh k b (he.trans_le a.property)]
  rw [cut_length _ _ _ he,zero_mul,zero_mul]

theorem read_eval (i : X) (p k b : Key Z d) (hb : b.val.length < d) :
    read (eval (widen z R S i - widen z R S x)) p (k,b) =
    (S * h z R i k p - S * h z R x k p) * eval (z i - z x) b := by
  rw [read,ite_eq_left hb,fresh_eval _ _ _ _ hb]
  rfl

theorem bill_eval (hS : 0 < S) (i : X) (p : Key Z d) :
    bill S (eval (widen z R S i - widen z R S x)) p =
    mix ((h z R x).col p - (h z R i).col p) (eval (z i - z x)) := by
  apply cut_read_congr
  intro k b hk
  change (-S⁻¹) * read (eval (widen z R S i - widen z R S x)) p (k,b) =
      (h z R x k p - h z R i k p) * eval (z i - z x) b
  rcases lt_or_ge b.val.length d with hb | hb
  · rw [read_eval _ _ _ _ _ _ _ hb]
    field_simp
    ring
  have he : k = empty Z d :=
    Subtype.ext (List.length_eq_zero_iff.mp (show k.val.length = 0 by omega))
  rw [he,h_empty,h_empty,read,ite_eq_right hb.not_gt]
  ring

theorem bill_eval_error (hS : 0 < S) (i : X) (p : Key Z d) :
    mix ((h z R x).col p)
        ((J Z d)ᵀ *ᵥ eval (widen z R S i - widen z R S x)) -
      bill S (eval (widen z R S i - widen z R S x)) p ∈ space z x := by
  rw [bill_eval z R x hS,J_widen_eval,mix_sub,sub_sub_cancel]
  exact translate_mem z x i (h_mem _ _ _ _)

end LogRank.Jet
