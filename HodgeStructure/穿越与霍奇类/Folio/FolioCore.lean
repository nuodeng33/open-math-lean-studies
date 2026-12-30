import FolioFirst
namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

theorem every_partition (R : Finset L) (ne : R.Nonempty) (J : Finset I)
    (b : L → I → ℚ) (ok : ∀ j ∈ J, Whole (∑ a ∈ R, b a j))
    (F : L → Finset (Finset I)) (hF : ∀ a, sides (F a)) :
    ∃ P, legal R J b F P ∧ ∀ f, fits R J F f →
      read R J f P = price R J f b ∧
      Whole (read R J f P) ∧ 0 < read R J f P ∧
      (∀ w, (∃ Q, legal R J b F Q ∧ read R J f Q = w) ↔
        Whole (w / read R J f P)) ∧
      (∀ Q, legal R J b F Q → 0 < read R J f Q →
        read R J f P ≤ read R J f Q) := by
  obtain ⟨P,h,e⟩ := common R J b F hF
  refine ⟨P,h,?_⟩
  intro f hf
  rw [e f hf]
  refine ⟨rfl,column_law R J f b hf.1 ok,price_pos _ _ _ _,
    grid ne J b F hF hf,?_⟩
  intro Q hQ pos
  exact smallest (price_pos _ _ _ _)
    ((grid ne J b F hF hf _).mp ⟨Q,hQ,rfl⟩) pos

end Folio
