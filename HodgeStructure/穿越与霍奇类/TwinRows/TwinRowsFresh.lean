import TwinRowsProject

namespace TwinRows

open Function Finset
open scoped Classical

variable {I V : Type*}

noncomputable def enlarge (f : I × Bool → V × Bool) :
    (I ⊕ V) × Bool → (I ⊕ V) × Bool
  | (.inl i,b) => (Sum.inr (f (i,b)).1,(f (i,b)).2)
  | (.inr v,b) =>
    if h : ∃ p, f p = (v,b) then
      (Sum.inl h.choose.1,h.choose.2)
    else (.inr v,b)

theorem sent (f : I × Bool → V × Bool) (hf : Injective f) (p : I × Bool) :
    enlarge f (.inr (f p).1,(f p).2) = (.inl p.1,p.2) := by
  have hh : ∃ q, f q = ((f p).1,(f p).2) := ⟨p,rfl⟩
  have hq : hh.choose = p := hf hh.choose_spec
  rw [enlarge,dite_eq_left hh,hq]

theorem enlarge_involutive (f : I × Bool → V × Bool) (hf : Injective f) :
    Involutive (enlarge f) := by
  rintro ⟨i|v,b⟩
  · rw [enlarge]
    exact sent f hf (i,b)
  · by_cases h : ∃ p, f p = (v,b)
    · have he := h.choose_spec
      rw [enlarge,dite_eq_left h,enlarge]
      simp only [Prod.mk.eta,he]
    · rw [enlarge,dite_eq_right h,enlarge,dite_eq_right h]

end TwinRows
