module

public import LogRank.JetProbe

/-! A sharper probe charge uses only the energy lost when old words are retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem fresh_ne_old (t : Slot Z d) (ht : short t) (v : Key Z d) : fresh t ≠ old v := by
  intro he
  have hv := congrArg Subtype.val he
  rw [fresh_val _ ht] at hv
  change _ = v.val.map Sum.inl at hv
  cases h : v.val <;> simp [h] at hv

variable [Fintype Z]

theorem J_fresh (v : Key Z d → ℝ) (t : Slot Z d) (ht : short t) :
    (J Z d *ᵥ v) (fresh t) = 0 := by
  change (∑ i, J Z d (fresh t) i * v i) = 0
  exact sum_eq_zero fun i _ => by simp [J,fresh_ne_old t ht i]

theorem bill_sub_J (S : ℝ) (u : Key (W Z d) d → ℝ) (v : Key Z d → ℝ) (p : Key Z d) :
    bill S (u - J Z d *ᵥ v) p = bill S u p := by
  have hh : read (u - J Z d *ᵥ v) p = read u p := by
    funext t
    unfold read
    split
    · next ht => rw [Pi.sub_apply,J_fresh v (p,t) ht,sub_zero]
    rfl
  rw [bill,hh]
  rfl

theorem J_loss (u : Key (W Z d) d → ℝ) :
    (u - J Z d *ᵥ (J Z d)ᵀ *ᵥ u) ⬝ᵥ (u - J Z d *ᵥ (J Z d)ᵀ *ᵥ u) =
    u ⬝ᵥ u - test (J Z d)ᵀ u := by
  let v := (J Z d)ᵀ *ᵥ u
  have he : u ⬝ᵥ (J Z d *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose]
  change (u - J Z d *ᵥ v) ⬝ᵥ (u - J Z d *ᵥ v) = u ⬝ᵥ u - v ⬝ᵥ v
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (J Z d *ᵥ v) u,he,
    show (J Z d *ᵥ v) ⬝ᵥ (J Z d *ᵥ v) = v ⬝ᵥ v from J_isometry v,sub_self,sub_zero]

theorem bill_loss (S : ℝ) (u : Key (W Z d) d → ℝ) :
    ∑ p, bill S u p ⬝ᵥ bill S u p ≤ (4:ℝ)^d / S^2 * (u ⬝ᵥ u - test (J Z d)ᵀ u) := by
  simpa only [bill_sub_J,J_loss] using bill_bound S (u - J Z d *ᵥ (J Z d)ᵀ *ᵥ u)

variable {X : Type} (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem append_probe_loss (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    (∑ p, let v := mix ((h z R x).col p) ((B z R S x)ᵀ *ᵥ w)
          (v - E z x *ᵥ v) ⬝ᵥ (v - E z x *ᵥ v)) ≤
      (4:ℝ)^d / S^2 * (w ⬝ᵥ w - test (B z R S x)ᵀ w) := by
  refine le_trans ?_ ((bill_loss S (E (widen z R S) x *ᵥ w)).trans ?_)
  · refine sum_le_sum fun p _ => ?_
    have he := append_residual z R x hS w p
    dsimp only at he ⊢
    rw [he]
    exact proj_residual (E_symm _ _) (E_idem _ _) _
  simp only [test,B_trans]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (E_contractive _ _ _) le_rfl) (by positivity)

end LogRank.Jet
