import SharedBoth
import SharedClifford

namespace KSShared
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem changed {f g u w p q : V →ₗ[K] V} (orth : OrthogonalPair f g u w)
    (hd : finrank K V = 512) (nonorth : ∀ x, p (q x) + q (p x) = x) :
    (finrank K (LinearMap.ker f) = 256 ∧
      finrank K (LinearMap.ker (OrthogonalPair.inside f u orth.anti)) = 128) ∧
    ∃ x, x ≠ 0 ∧ f x = 0 ∧ u x = 0 ∧ ¬ (p x = 0 ∧ q x = 0) := by
  have dims := count orth hd
  refine ⟨dims, ?_⟩
  have hp : 0 < finrank K (LinearMap.ker (OrthogonalPair.inside f u orth.anti)) := by
    rw [dims.2]
    decide
  have hi := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker (OrthogonalPair.inside f u orth.anti))
  have hv : x.val.val ≠ 0 := by
    intro e
    apply hx
    exact Subtype.ext (Subtype.ext e)
  refine ⟨x.val.val,hv,x.val.property,?_,fun h => hv (transverse _ _ nonorth _ h.1 h.2)⟩
  exact congrArg Subtype.val x.property

/-- Nonincrease is formal, constancy along flags is the separate geometry. -/
theorem plateau (r : ℕ → ℕ) (e : ℕ) (he : e ≤ 8)
    (top : r 1 ≤ e) (bot : 1 ≤ r 9)
    (mon : ∀ k, 1 ≤ k → k ≤ 8 → r (k+1) ≤ r k)
    (fixed : ∀ k, 1 ≤ k → k ≤ 8 → r (k+1) = r k → r k = e) :
    r 1 = e ∧ r 2 = e := by
  have ste : ∀ k, 1 ≤ k → k ≤ 8 → r k < e → r (k+1) < r k := by
    intro k hk hl h
    have hh := mon k hk hl
    have hu := fixed k hk hl
    omega
  have h₂ : r 2 ≤ r 1 := mon 1 (by decide) (by decide)
  have ge : e ≤ r 2 := by
    by_contra h
    have d₂ : r 3 < r 2 := ste 2 (by decide) (by decide) (by omega)
    have d₃ : r 4 < r 3 := ste 3 (by decide) (by decide) (by omega)
    have d₄ : r 5 < r 4 := ste 4 (by decide) (by decide) (by omega)
    have d₅ : r 6 < r 5 := ste 5 (by decide) (by decide) (by omega)
    have d₆ : r 7 < r 6 := ste 6 (by decide) (by decide) (by omega)
    have d₇ : r 8 < r 7 := ste 7 (by decide) (by decide) (by omega)
    have d₈ : r 9 < r 8 := ste 8 (by decide) (by decide) (by omega)
    omega
  omega

theorem minor (e k : ℕ) (he : e ≤ 8) (hk : k ≤ e) :
    k*(e-k) < 17 := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem sizes (r : ℕ → ℕ) (e : ℕ) (he : e ≤ 8)
    (top : r 1 ≤ e) (bot : 1 ≤ r 9)
    (mon : ∀ k, 1 ≤ k → k ≤ 8 → r (k+1) ≤ r k)
    (fixed : ∀ k, 1 ≤ k → k ≤ 8 → r (k+1) = r k → r k = e) :
    (r 1 = e ∧ r 2 = e) ∧ ∀ k, k ≤ e → k*(e-k) < 17 :=
  ⟨plateau r e he top bot mon fixed, fun k => minor e k he⟩

end KSShared
