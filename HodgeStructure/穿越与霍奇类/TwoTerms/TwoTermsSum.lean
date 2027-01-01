import TwoTermsBase

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem plus {f g : ℚ → A} {d : ℕ} (h : Bound d f) (k : Bound d g) :
    Bound d (fun t => f t + g t) := by
  intro l
  obtain ⟨p,hp,ep⟩ := h l
  obtain ⟨q,hq,eq⟩ := k l
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun t => by rw [eval_add,ep,eq,map_add]⟩

theorem minus {f g : ℚ → A} {d : ℕ} (h : Bound d f) (k : Bound d g) :
    Bound d (fun t => f t - g t) := by
  intro l
  obtain ⟨p,hp,ep⟩ := h l
  obtain ⟨q,hq,eq⟩ := k l
  exact ⟨p-q,by simpa using (natDegree_sub_le_of_le hp hq),fun t => by rw [eval_sub,ep,eq,map_sub]⟩

end TwoTerms
