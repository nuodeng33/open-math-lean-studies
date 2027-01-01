import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! A critical parameter divisor has three different positions above each
singular value and repeated copies of isolated points elsewhere.  A nonidentity
deck transformation can pair only two distinct positions in the same triple. -/

namespace KSAbel

open Function

abbrev Site (t r : ℕ) := (Fin t × Fin 3) ⊕ Fin r

def Pairs {t r k : ℕ} (g : Fin k × Bool → Site t r) : Prop :=
  Injective g ∧ ∀ i : Fin k, ∃ c : Fin t, ∀ b : Bool, ∃ j : Fin 3,
    g (i,b) = Sum.inl (c,j)

theorem capacity {t r k : ℕ} (g : Fin k × Bool → Site t r)
    (h : Pairs g) : k ≤ t := by
  obtain ⟨hi,hs⟩ := h
  choose c hc using hs
  choose j hj using hc
  have hinj : Injective c := by
    intro x y hxy
    by_contra ne
    let z : Bool → Fin k := fun b => if b then x else y
    have hz : Injective z := by
      intro a b hab
      cases a <;> cases b <;> simp_all [z]
    have he : ∀ b, c (z b) = c y := by
      intro b
      cases b <;> simp [z, hxy]
    have h' : Injective (fun uv : Bool × Bool => j (z uv.1) uv.2) := by
      rintro ⟨a,b⟩ ⟨a',b'⟩ heq
      have gg : g (z a,b) = g (z a',b') := by
        rw [hj,hj,he,he]
        exact congrArg (fun l => Sum.inl (c y,l)) heq
      have h'' := Prod.mk.inj (hi gg)
      exact Prod.ext (hz h''.1) h''.2
    have bad := Fintype.card_le_of_injective _ h'
    simp at bad
  simpa using Fintype.card_le_of_injective _ hinj

theorem realize (t r : ℕ) : ∃ g : Fin t × Bool → Site t r, Pairs g := by
  let f : Bool → Fin 3 := fun b => if b then 1 else 0
  have hf : Injective f := by
    intro a b
    cases a <;> cases b <;> decide
  refine ⟨fun x => Sum.inl (x.1, f x.2), ?_, fun i => ⟨i,fun b => ⟨f b,rfl⟩⟩⟩
  rintro ⟨a,b⟩ ⟨a',b'⟩ heq
  have hh := Prod.mk.inj (Sum.inl.inj heq)
  exact Prod.ext hh.1 (hf hh.2)

theorem graph_limit (g : ℕ) (hg : 22 ≤ g) :
    Fintype.card (Site 29 (8*g-29)) = 8*g+58 ∧
    (∀ (k : ℕ) (f : Fin k × Bool → Site 29 (8*g-29)), Pairs f →
        8*g ≤ (8*g + 58) - 2*k) ∧
    (∃ f : Fin 29 × Bool → Site 29 (8*g-29), Pairs f) := by
  refine ⟨?_, fun k f h => ?_, realize _ _⟩
  · simp [Site]
    omega
  have hh := capacity f h
  omega

end KSAbel