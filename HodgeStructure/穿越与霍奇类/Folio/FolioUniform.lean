import FolioLaw
namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

def fits (R : Finset L) (J : Finset I) (F : L → Finset (Finset I)) (f : I → L) :=
  (∀ j ∈ J, f j ∈ R) ∧ ∀ a ∈ R, slots J f a ∈ F a

def legal (R : Finset L) (J : Finset I) (b : L → I → ℚ)
    (F : L → Finset (Finset I)) (P : L → Finset I → ℚ) :=
  ∀ a ∈ R, valid J (b a) (P a) ∧ supported (F a) (P a)

theorem realize (R : Finset L) (J : Finset I) (b : L → I → ℚ)
    (F : L → Finset (Finset I)) (hF : ∀ a, sides (F a)) (n : L → ℤ) :
    ∃ P, legal R J b F P ∧ ∀ f, fits R J F f →
      read R J f P = (∏ a ∈ R, (n a : ℚ)) * price R J f b := by
  choose P v h e using fun a => simultaneous J (b a) (hF a) (fun _ => n a)
  refine ⟨P,fun a _ => ⟨v a,h a⟩,?_⟩
  intro f hf
  rw [read,price,←prod_mul_distrib]
  exact prod_congr rfl (fun a ha => e a _ (hf.2 a ha))

theorem common (R : Finset L) (J : Finset I) (b : L → I → ℚ)
    (F : L → Finset (Finset I)) (hF : ∀ a, sides (F a)) :
    ∃ P, legal R J b F P ∧ ∀ f, fits R J F f →
      read R J f P = price R J f b := by
  simpa using realize R J b F hF (fun _ => 1)

theorem grid {R : Finset L} (ne : R.Nonempty) (J : Finset I) (b : L → I → ℚ)
    (F : L → Finset (Finset I)) (hF : ∀ a, sides (F a)) {f : I → L}
    (hf : fits R J F f) (w : ℚ) :
    (∃ P, legal R J b F P ∧ read R J f P = w) ↔ Whole (w / price R J f b) := by
  constructor
  · rintro ⟨P,v,rfl⟩
    exact ratio b P (fun a h => (v _ h).1)
      (fun a h => separate (hF a) (v _ h).2 (hf.2 _ h) J)
  · obtain ⟨c,hc⟩ := ne
    rintro ⟨z,hz⟩
    obtain ⟨P,v,e⟩ := realize R J b F hF (fun a => if a = c then z else 1)
    refine ⟨P,v,?_⟩
    rw [e f hf, prod_eq_single_of_mem c hc]
    · simp [hz,div_mul_cancel₀ _ (price_ne R J f b)]
    · intro a _ ha
      simp [ha]

end Folio
