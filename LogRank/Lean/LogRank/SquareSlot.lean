module

public import LogRank.SquareSlotPositive

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix

variable {I J : Type} [Fintype I] {s : ℕ} {U : (Fin s → I) → ℝ}

/-- Any finite collection of permutations containing the original placement
has at least its contribution to the pairing. Repetitions are allowed. -/
theorem twice_sum_ge (hU : Invariant U) (S : Finset J)
    (π : J → Perm (Fin (s+s))) (h : ∃ j ∈ S, π j = Equiv.refl _) :
    (U ⬝ᵥ U)^2 ≤ twice U ⬝ᵥ
      (fun x => ∑ j ∈ S, twice U (x ∘ π j)) := by
  obtain ⟨k,hk,he⟩ := h
  have first : (U ⬝ᵥ U)^2 = twice U ⬝ᵥ (twice U ∘ (fun x => x ∘ π k)) := by
    rw [he, ← twice_norm]
    rfl
  calc
    _ = _ := first
    _ ≤ ∑ j ∈ S, twice U ⬝ᵥ (twice U ∘ (fun x => x ∘ π j)) :=
      single_le_sum (fun j _ => twice_perm_nonneg hU (π j)) hk
    _ = _ := by
      simp only [dotProduct, Function.comp_apply, mul_sum]
      rw [sum_comm]

theorem twice_perm_sum_ge (hU : Invariant U) (S : Finset (Perm (Fin (s+s))))
    (h : Equiv.refl _ ∈ S) :
    (U ⬝ᵥ U)^2 ≤ twice U ⬝ᵥ
      (fun x => ∑ σ ∈ S, twice U (x ∘ σ)) :=
  twice_sum_ge hU S id ⟨_,h,rfl⟩

theorem twice_sum_mass (hU : Invariant U) (S : Finset J)
    (π : J → Perm (Fin (s+s))) (h : ∃ j ∈ S, π j = Equiv.refl _) :
    (U ⬝ᵥ U)^2 ≤ Match.mass (fun x => ∑ j ∈ S, twice U (x ∘ π j)) := by
  let V : (Fin (s+s) → I) → ℝ := fun x => ∑ j ∈ S, twice U (x ∘ π j)
  have hl : (U ⬝ᵥ U)^2 ≤ twice U ⬝ᵥ V := twice_sum_ge hU S π h
  have hn : 0 ≤ (V - twice U) ⬝ᵥ (V - twice U) := Match.mass_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm V (twice U),
    twice_norm] at hn
  change _ ≤ V ⬝ᵥ V
  linarith

end LogRank.Square
