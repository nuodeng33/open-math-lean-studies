module

public import LogRank.SlotEntropyMixture

/-! Refresh a single coordinate. The next child is selected after measuring
all the pairwise overlaps at this coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotEntropy

open Finset Matrix Angle StatePick PairLaw
open scoped Classical

variable {Q D I : Type} [Fintype D] [Nonempty D] [Fintype I]

def loss (T : D → Matrix I I ℝ) :=
  1 - mean (fun a => mean (fun c => (T a * T c).trace))

theorem loss_le {X : Type} [Fintype X] [Nonempty X]
    (α : Matrix X I ℝ) (β : D → Matrix X I ℝ)
    (hu : ∀ d x, β d x ⬝ᵥ β d x = 1) :
    loss (fun d => (spectrum (β d)).rt) ≤
      2 * mean (fun d => mass ((spectrum (β d)).rt - (spectrum α).rt)) := by
  let e (d : D) := mass ((spectrum (β d)).rt - (spectrum α).rt)
  have he (a c : D) :
      1 - ((spectrum (β a)).rt * (spectrum (β c)).rt).trace ≤ e a + e c := by
    have h := near (spectrum (β a)).rt (spectrum (β c)).rt (spectrum α).rt
    rw [mass_diff,(spectrum (β a)).rt_mass,(spectrum (β c)).rt_mass,
      (spectrum (β c)).rt_symm,density_trace (hu a),density_trace (hu c)] at h
    unfold e
    linarith only [h]
  have h := PairLaw.mono fun a => PairLaw.mono fun c => he a c
  simp only [PairLaw.diff,PairLaw.plus,PairLaw.const] at h
  rw [loss,two_mul]
  exact h

variable [Fintype Q] [DecidableEq Q]

private def exchange (q : Q) : D × (Q → D) ≃ D × (Q → D) where
  toFun t := (t.2 q, Function.update t.2 q t.1)
  invFun t := (t.2 q, Function.update t.2 q t.1)
  left_inv t := by simp
  right_inv t := by simp

theorem refresh (q : Q) (g : (Q → D) → ℝ) :
    mean (fun d => mean (fun v => g (Function.update v q d))) = mean g := by
  have h := Equiv.sum_comp (exchange q) (fun t => g t.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul] at h
  simp only [as_sum,← Finset.sum_div,h]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

def child (α : Matrix (Q → D) I ℝ) (q : Q) (d : D) :=
  α.submatrix (fun v => Function.update v q d) id

theorem step (α : Matrix (Q → D) I ℝ) (hu : ∀ v, α v ⬝ᵥ α v = 1) (q : Q) :
    ∃ d : D, loss (fun a => (spectrum (child α q a)).rt) ≤
      2 * ((spectrum (child α q d)).val - (spectrum α).val) := by
  have hm : ∀ i j, mean (fun d => density (child α q d) i j) = density α i j := by
    intro i j
    simp only [density_entry,child,submatrix_apply,id_eq]
    exact refresh q (fun v => α v i * α v j)
  obtain ⟨d,_,hd⟩ := exists_max_image univ
    (fun d => (spectrum (child α q d)).val) univ_nonempty
  have hv : mean (fun a => (spectrum (child α q a)).val) ≤ (spectrum (child α q d)).val :=
    PairLaw.cap (fun a => hd a (mem_univ a))
  refine ⟨d,le_trans (loss_le α (child α q)
    (fun a v => hu (Function.update v q a))) ?_⟩
  exact mul_le_mul_of_nonneg_left ((mixture hm).trans
    (sub_le_sub hv le_rfl)) (by norm_num)

end LogRank.SlotEntropy
