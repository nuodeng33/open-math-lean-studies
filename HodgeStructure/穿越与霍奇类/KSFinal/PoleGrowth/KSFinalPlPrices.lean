import KSFinalHdShape

namespace KSFinal
namespace PoleGrowth

open KSFinal.OneDet KSFinal.RamifiedJet PowerSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
variable {D : Derivation ℚ K K} {x : K⟦X⟧} {s g : ℕ}

def ready (D : Derivation ℚ K K) (x : K⟦X⟧) (n d : ℕ) :=
  Fits (jet K n ∘ taylor D x) d 0

def all_zero (D : Derivation ℚ K K) (x : K⟦X⟧) (n r : ℕ) :=
  ∀ f g : Fin (r+1) → ℕ, (minor (jet K n ∘ taylor D x) f g).det = 0

def least (P : ℕ → Prop) (d : ℕ) := P d ∧ ∀ i, i < d → ¬ P i

/-- Only one zero-order witness and obstructions in orders zero and one.
No assumptions concerning the later jets occur here. -/
def first_gap (D : Derivation ℚ K K) (x : K⟦X⟧) (s g : ℕ) :=
  least (ready D x 0) s ∧ ∀ i, i < s + g → ¬ ready D x 1 i

noncomputable def ν (D : Derivation ℚ K K) (x : K⟦X⟧) (d : ℕ) :=
  (leading (taylor D x) d).order

theorem automatic (D : Derivation ℚ K K) (x : K⟦X⟧) (n : ℕ) {i j : ℕ}
    (h : i ≤ j) (hi : ready D x n i) : ready D x n j := by
  induction h with
  | refl => exact hi
  | step _ ih => exact enlarge _ _ ih

theorem price_iff (D : Derivation ℚ K K) (x : K⟦X⟧) (n r : ℕ) :
    all_zero D x n r ↔ (↑(n+1) : ℕ∞) ≤ ν D x (r+1) := by
  have he := series_minor D (taylor D x) (tower_rule D x) (r+1) n
  simp only [map_minor] at he
  exact he.symm.trans (vanish_iff (q := n) _)

theorem step_law (D : Derivation ℚ K K) (x : K⟦X⟧) (i : ℕ) :
    ∃ a : ℕ∞, ν D x (i+1) = ν D x i + a ∧
      ∀ n : ℕ, ready D x n i ↔ (↑(n+1) : ℕ∞) ≤ a := by
  obtain ⟨b,hb,he⟩ := recurrence_budget D x i
  exact ⟨b.order, by unfold ν; rw [hb, order_mul], he⟩

theorem monotone (D : Derivation ℚ K K) (x : K⟦X⟧) :
    Monotone (ν D x) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨a,ha,_⟩ := step_law D x i
  rw [ha]
  exact le_self_add

end PoleGrowth
end KSFinal
