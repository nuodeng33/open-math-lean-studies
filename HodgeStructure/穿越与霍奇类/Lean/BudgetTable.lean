import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
An elementary order calculation. A rectangle with corner q and weight w
contributes up to q, with default value 1. No analytic realization theorem
is assumed or proved in this file.
-/

open scoped Classical
noncomputable section
namespace BudgetTable
variable {P : Type*} [PartialOrder P]

def Essential (f : P → ℕ) (q : P) : Prop :=
  1 < f q ∧ ∀ t : P, q < t → f t < f q

def quoteAt (M : Finset (P × ℕ)) (p : P) : ℕ :=
  max 1 (M.sup (fun a => if p ≤ a.1 then a.2 else 0))

theorem cost_le {M : Finset (P × ℕ)} {p : P} {n : ℕ} :
    quoteAt M p ≤ n ↔ 1 ≤ n ∧ ∀ a ∈ M, p ≤ a.1 → a.2 ≤ n := by
  rw [quoteAt, max_le_iff, Finset.sup_le_iff]
  refine and_congr_right fun _ => ⟨fun h a ha hpa => ?_,fun h a ha => ?_⟩
  · simpa only [ite_eq_left hpa] using h a ha
  · by_cases hp : p ≤ a.1
    · simpa only [ite_eq_left hp] using h a ha hp
    · simp [hp]

theorem antitone (M : Finset (P × ℕ)) : Antitone (quoteAt M) := by
  intro p q h
  obtain ⟨hl,hb⟩ := (cost_le (M := M) (p := p)).mp le_rfl
  exact cost_le.mpr ⟨hl,fun a ha hh => hb a ha (h.trans hh)⟩

theorem necessary {f : P → ℕ} {M : Finset (P × ℕ)}
    (hM : ∀ p, quoteAt M p = f p) {p : P} (he : Essential f p) : (p,f p) ∈ M := by
  have hle : ∀ u, ∀ a ∈ M, u ≤ a.1 → a.2 ≤ f u :=
    fun u => (cost_le.mp (hM u).le).2
  have h : ¬ quoteAt M p ≤ f p - 1 := by rw [hM]; have := he.1; omega
  rw [cost_le] at h
  have h₁ := he.1
  push Not at h
  obtain ⟨a,ha,hpa,hv⟩ := h (by omega)
  have heq : a.2 = f p := by have := hle p a ha hpa; omega
  have hx : p = a.1 := by
    by_contra hn
    have hl := he.2 a.1 (lt_of_le_of_ne hpa hn)
    exact (not_lt_of_ge (heq.symm.le.trans (hle a.1 a ha le_rfl))) hl
  rw [← heq, hx]
  simpa using ha

variable [Finite P]
def corners (f : P → ℕ) : Finset (P × ℕ) :=
  (Set.toFinite {p | Essential f p}).toFinset.image (fun p => (p,f p))

theorem corner_mem {f : P → ℕ} {p : P} (h : Essential f p) : (p,f p) ∈ corners f :=
  Finset.mem_image.mpr ⟨p,by simpa using h,rfl⟩

theorem realize {f : P → ℕ} (hf : Antitone f) (hp : ∀ p, 1 ≤ f p) (p : P) :
    quoteAt (corners f) p = f p := by
  apply le_antisymm
  · refine cost_le.mpr ⟨hp p,?_⟩
    intro a ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
    exact fun h => hf h
  · have hh := cost_le.mp (le_refl (quoteAt (corners f) p))
    by_cases h : f p ≤ 1
    · exact h.trans hh.1
    obtain ⟨q,hq,hm⟩ := Finite.exists_le_maximal
      (p := fun x => f p ≤ f x) (a := p) (le_refl _)
    have he : Essential f q := by
      refine ⟨lt_of_lt_of_le (lt_of_not_ge h) hm.1,?_⟩
      intro t ht
      exact lt_of_not_ge fun he' => ht.not_ge (hm.2 (hm.1.trans he') ht.le)
    exact hm.1.trans (hh.2 _ (corner_mem he) hq)

theorem minimum {f : P → ℕ} {M : Finset (P × ℕ)}
    (hM : ∀ p, quoteAt M p = f p) : corners f ⊆ M := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  exact necessary hM (by simpa using hp)

end BudgetTable
