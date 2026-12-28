module

public import LogRank.SpreadFiber

/-! Joint entropy, chain rule, and data processing on finite sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def info (p : Law A) (F : A → B) := H (law p F)
def joint (p : Law A) (F : A → B) (J : A → C) := info p fun a => (F a,J a)
def given (p : Law A) (J : A → C) (F : A → B) := joint p F J - info p F

theorem info_E (p : Law A) (F : A → B) :
    info p F = E p (fun a => -log ((law p F).val (F a))) := by rw [info,H_eq,E_law]

theorem info_id (p : Law A) : info p (fun x => x) = H p := by rw [info,law_id]

theorem info_same (p : Law A) {F : A → B} {J : A → C}
    (h : ∀ a b, F a = F b ↔ J a = J b) : info p F = info p J := by
  rw [info_E,info_E]
  apply E_eq
  intro a _
  simp only [law,h]

theorem info_mono (p : Law A) {F : A → B} {J : A → C}
    (h : ∀ a b, J a = J b → F a = F b) : info p F ≤ info p J := by
  rw [info_E,info_E]
  apply E_le
  intro a ha
  apply neg_le_neg
  apply log_le_log (law_pos p J ha)
  apply sum_le_sum
  intro b _
  by_cases he : J b = J a
  · simp [he,h _ _ he]
  rw [ite_eq_right he]
  exact ite_nonneg (nn p b) le_rfl

theorem joint_comm (p : Law A) (F : A → B) (J : A → C) :
    joint p F J = joint p J F :=
  info_same p fun _ _ => by simp [and_comm]

theorem joint_full (p : Law A) (F : A → B) :
    joint p F (fun x => x) = H p :=
  H_inj p fun _ _ h => congrArg Prod.snd h

theorem joint_atom (p : Law A) (F : A → B) (J : A → C) (a : A) :
    (law p F).val (F a) * (law (fiber p F (F a)) J).val (J a) =
      (law p (fun z => (F z,J z))).val (F a,J a) := by
  change _ * (∑ z, if J z = J a then (fiber p F (F a)).val z else 0) = _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : J z = J a <;> simp [h,fiber_mul]

theorem conditional (p : Law A) (J : A → C) (F : A → B) :
    E (law p F) (fun b => info (fiber p F b) J) = given p J F := by
  have he := E_fiber p F (fun b a => -log ((law (fiber p F b) J).val (J a)))
  simp only [info_E,given,joint,← E_sub]
  rw [he]
  apply E_eq
  intro a ha
  have h₁ := law_pos p F ha
  have h₂ : 0 < (fiber p F (F a)).val a := by
    apply pos_of_mul_pos_right _ h₁.le
    rw [fiber_mul,ite_eq_left rfl]
    exact ha
  rw [← joint_atom,Real.log_mul h₁.ne' (law_pos _ J h₂).ne']
  ring

end LogRank.Spread
