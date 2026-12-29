module

public import LogRank.SlotEntropyStep

/-! Independent coordinate choices with a common total entropy budget.
Each pull may keep previously fixed coordinates and has a uniform source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotEntropy

open Finset Matrix PairLaw
open scoped Classical
variable {Q D I : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [Fintype I]

theorem select (S : Finset Q) (α : Matrix (Q → D) I ℝ) (hu : ∀ x, α x ⬝ᵥ α x = 1) :
    ∃ pull : Q → D → (Q → D) → (Q → D),
      (∀ q ∈ S, ∀ d v, pull q d v q = d) ∧
      (∑ q ∈ S, loss (fun d => (spectrum (α.submatrix (pull q d) id)).rt)) ≤
        -2 * (spectrum α).val := by
  induction S using Finset.induction_on generalizing α with
  | empty =>
    refine ⟨fun _ _ v => v,by simp,?_⟩
    rw [sum_empty]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      ((spectrum α).nonpos (density_trace hu).le)
  | @insert q S hq ih =>
    obtain ⟨d,hd⟩ := step α hu q
    obtain ⟨p,hp,hs⟩ := ih (child α q d) (fun v => hu (Function.update v q d))
    let F (t : Q) (a : D) (v : Q → D) :=
      if t = q then Function.update v q a else Function.update (p t a v) q d
    refine ⟨F,?_,?_⟩
    · intro t ht a v
      rcases mem_insert.mp ht with rfl|ht
      · simp [F]
      have h : t ≠ q := fun h => hq (h ▸ ht)
      simp only [F,ite_eq_right h,Function.update_of_ne h,hp _ ht]
    · have he (t : Q) (ht : t ∈ S) (a : D) :
          α.submatrix (F t a) id = (child α q d).submatrix (p t a) id := by
        have h : t ≠ q := fun h => hq (h ▸ ht)
        ext i j
        simp only [child,submatrix_apply,F,ite_eq_right h,id_eq]
      have hq' (a : D) : α.submatrix (F q a) id = child α q a := by
        ext i j
        simp [child,F]
      rw [sum_insert hq]
      change loss (fun a => (spectrum (α.submatrix (F q a) id)).rt) + _ ≤ _
      have hx := congrArg (fun g : D → Matrix (Q → D) I ℝ =>
        loss (fun a => (spectrum (g a)).rt)) (funext hq')
      have hb := hx.trans_le hd
      have ht : (∑ t ∈ S, loss (fun a => (spectrum (α.submatrix (F t a) id)).rt)) ≤
          -2 * (spectrum (child α q d)).val := by
        refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
        intro t h
        exact congrArg (fun g : D → Matrix (Q → D) I ℝ =>
          loss (fun a => (spectrum (g a)).rt)) (funext (he t h))
      exact (add_le_add hb ht).trans (by apply le_of_eq; ring)

theorem bound {k : ℕ} (α : Matrix (Q → D) I ℝ) (hu : ∀ x, α x ⬝ᵥ α x = 1)
    (hr : α.rank ≤ 2^k) :
    ∃ (pull : Q → D → (Q → D) → (Q → D)) (T : Q → D → Matrix I I ℝ),
      (∀ q d v, pull q d v q = d) ∧ (∀ q d, (T q d).PosSemidef) ∧
      (∀ q d, T q d * T q d = (Fintype.card (Q → D) : ℝ)⁻¹ •
        ((α.submatrix (pull q d) id)ᵀ * (α.submatrix (pull q d) id))) ∧
      (∑ q, (1 - mean (fun a => mean (fun c => (T q a * T q c).trace)))) ≤
        2 * (1+(k:ℝ)) := by
  obtain ⟨p,hp,hs⟩ := select univ α hu
  refine ⟨p,fun q d => (spectrum (α.submatrix (p q d) id)).rt,fun q => hp q (mem_univ _),
    fun _ _ => root_pos _,fun _ _ => StatePick.View.rt_sq _,hs.trans ?_⟩
  have hl := (spectrum α).lower (density_trace hu).le ((density_rank α).trans hr)
  linarith only [hl]

end LogRank.SlotEntropy
