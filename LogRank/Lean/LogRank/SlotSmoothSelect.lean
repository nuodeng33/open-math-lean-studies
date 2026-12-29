module

public import LogRank.SlotSmoothPrice

/-! Select a prefix for each coordinate in a descending entropy path. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Finset Matrix Angle StatePick SlotEntropy PairLaw Real
open scoped Classical
variable {Q D I X : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype X] {M : ℝ}

def error (M : ℝ) (α : Matrix X I ℝ) (β : D → Matrix X I ℝ) :=
  mean (fun d => mass ((spectrum (β d)).rt -
    smooth (spectrum (β d)) (spectrum α) M * (spectrum α).rt))

theorem advance (hM : 4 ≤ log M) (hp : 0 < M)
    (α : Matrix (Q → D) I ℝ) (hu : ∀ x, α x ⬝ᵥ α x = 1) (q : Q) :
    ∃ d : D, error M α (child α q) ≤
      1/M + 4 * ((spectrum (child α q d)).val - (spectrum α).val) / log M := by
  have hm : ∀ i j, mean (fun d => density (child α q d) i j) = density α i j := by
    intro i j
    simp only [density_entry,child,submatrix_apply,id_eq]
    exact refresh q (fun v => α v i * α v j)
  obtain ⟨d,_,hd⟩ := exists_max_image univ
    (fun d => (spectrum (child α q d)).val) univ_nonempty
  have hv : mean (fun a => (spectrum (child α q a)).val) ≤ (spectrum (child α q d)).val :=
    PairLaw.cap (fun a => hd a (mem_univ a))
  refine ⟨d,(average hM hp (fun a v => hu (Function.update v q a)) hm).trans ?_⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub hv le_rfl) (by norm_num)) (by linarith only [hM]))

theorem select (hM : 4 ≤ log M) (hp : 0 < M)
    (S : Finset Q) (α : Matrix (Q → D) I ℝ) (hu : ∀ x, α x ⬝ᵥ α x = 1) :
    ∃ (pull : Q → D → (Q → D) → (Q → D)) (P : Q → Matrix (Q → D) I ℝ),
      (∀ q ∈ S, ∀ d v, pull q d v q = d) ∧ (∀ q x, P q x ⬝ᵥ P q x = 1) ∧
      (∑ q ∈ S, error M (P q) (fun d => α.submatrix (pull q d) id)) ≤
        (S.card : ℝ)/M - 4*(spectrum α).val/log M := by
  induction S using Finset.induction_on generalizing α with
  | empty =>
    refine ⟨fun _ _ v => v,fun _ => α,by simp,fun _ => hu,?_⟩
    rw [sum_empty,card_empty,Nat.cast_zero,zero_div]
    exact sub_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((spectrum α).nonpos (density_trace hu).le))
      (by linarith only [hM]))
  | @insert q S hq ih =>
    obtain ⟨d,hd⟩ := advance hM hp α hu q
    obtain ⟨p,P,ha,hb,hs⟩ := ih (child α q d) (fun v => hu (Function.update v q d))
    let F (t : Q) (a : D) (v : Q → D) :=
      if t = q then Function.update v q a else Function.update (p t a v) q d
    let W (t : Q) := if t = q then α else P t
    refine ⟨F,W,?_,?_,?_⟩
    · intro t ht a v
      rcases mem_insert.mp ht with rfl|ht
      · simp [F]
      have h : t ≠ q := fun h => hq (h ▸ ht)
      simp only [F,ite_eq_right h,Function.update_of_ne h,ha _ ht]
    · intro t x
      unfold W
      split
      · exact hu _
      exact hb _ _
    · have he (t : Q) (ht : t ∈ S) (a : D) :
          α.submatrix (F t a) id = (child α q d).submatrix (p t a) id := by
        have h : t ≠ q := fun h => hq (h ▸ ht)
        ext i j
        simp only [child,submatrix_apply,F,ite_eq_right h,id_eq]
      have hq' (a : D) : α.submatrix (F q a) id = child α q a := by
        ext i j
        simp [child,F]
      rw [sum_insert hq,card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one]
      have hx := congrArg (error M α) (funext hq')
      have hw : W q = α := ite_eq_left (show q = q from rfl)
      rw [hw]
      have ht : (∑ t ∈ S, error M (W t) (fun a => α.submatrix (F t a) id)) ≤
          (S.card : ℝ)/M - 4*(spectrum (child α q d)).val/log M := by
        refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
        intro t h
        rw [show W t = P t from ite_eq_right (fun h' : t = q => hq (h' ▸ h))]
        exact congrArg (error M (P t)) (funext (he t h))
      exact (add_le_add (hx.trans_le hd) ht).trans (by apply le_of_eq; ring)

end LogRank.SlotSmooth
