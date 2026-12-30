import FolioTogether
namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

theorem normalized {J U : Finset I} {b : I → ℚ} {P : Finset I → ℚ}
    (inc : U ⊆ J) (ok : valid J b P) (hi : isolated P U (J \ U)) :
    Whole (P U / step J b U) := by
  have e : U ∪ (J \ U) = J := by
    ext j
    by_cases h : j ∈ U
    · simp [h, inc h]
    · simp [h]
  have a := numerator_bound (show Disjoint U (J \ U) from
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)) (e.symm ▸ ok) hi
  rwa [step,div_eq_mul_inv,mul_inv,inv_inv,mul_comm (P U),mul_assoc]

theorem sharp (J : Finset I) (b : I → ℚ) {F : Finset (Finset I)}
    (h : sides F) (inside : ∀ U ∈ F, U ⊆ J) (c : Finset I → ℚ) :
    (∃ P, valid J b P ∧ supported F P ∧ ∀ U ∈ F, P U = c U) ↔
       ∀ U ∈ F, Whole (c U / step J b U) := by
  constructor
  · rintro ⟨P,ok,sub,e⟩ U hu
    rw [←e U hu]
    exact normalized (inside U hu) ok (separate h sub hu J)
  · intro hq
    choose! a ha using hq
    obtain ⟨P,ok,sub,hP⟩ := simultaneous J b h a
    refine ⟨P,ok,sub,?_⟩
    intro U hu
    rw [hP U hu,ha U hu,div_mul_cancel₀ _ (step_ne _ _ _)]

end Folio
