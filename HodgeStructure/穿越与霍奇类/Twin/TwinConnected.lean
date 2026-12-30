import TwinMotion

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I]
  {E : I → I → ℤˣ → Prop}

inductive Trail (E : I → I → ℤˣ → Prop) (i : I) : I → ℤˣ → Prop
| start : Trail E i i 1
| next {j k : I} {s t : ℤˣ} (h : Trail E i j s) (g : E j k t) : Trail E i k (s*t)

def Connected (E : I → I → ℤˣ → Prop) : Prop :=
  (∀ i j s, E i j s → i ≠ j) ∧ ∀ i j s, Trail E i j s

theorem direct_move {i j : I} {s : ℤˣ} (h : E i j s) :
    Available E i j s := fun x => Travel.go x h

theorem any_sign (hc : Connected E) {i j : I} (ne : i ≠ j) :
    ∃ s, Available E i j s := by
  suffices H : ∀ k s, Trail E i k s → i ≠ k → ∃ t, Available E i k t from
    H j 1 (hc.2 i j 1) ne
  intro k s tr
  induction tr with
  | start => exact fun h => (h rfl).elim
  | @next x y a b _ g ih =>
    intro h
    by_cases he : i = x
    · subst x; exact ⟨b,direct_move g⟩
    obtain ⟨r,hr⟩ := ih he
    exact ⟨r*b,triangle he (hc.1 _ _ _ g) h hr (direct_move g)⟩

theorem both_or_equal {i j : I} {s t : ℤˣ} (h : Available E i j s)
    (k : Available E i j t) (hn : s ≠ t) (u : ℤˣ) : Available E i j u := by
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    rcases Int.units_eq_one_or t with rfl|rfl <;>
    rcases Int.units_eq_one_or u with rfl|rfl <;> first | assumption | exact (hn rfl).elim

theorem connected_moves (hc : Connected E) {i j : I} (ne : i ≠ j)
    (s : ℤˣ) : Available E i j s := by
  by_contra bad
  have only (k : I) (hk : i ≠ k) (t u : ℤˣ) (h : Available E i k t)
      (g : Available E i k u) : t = u := by
    by_contra hn
    apply bad
    by_cases hkj : k = j
    · subst k; exact both_or_equal h g hn s
    obtain ⟨v,hv⟩ := any_sign hc hkj
    have hw := triangle hk hkj ne (both_or_equal h g hn (s*v)) hv
    rwa [mul_assoc,Int.units_mul_self,mul_one] at hw
  have walk (x : I) (a : ℤˣ) (tr : Trail E i x a) :
      (i = x → a = 1) ∧ (i ≠ x → Available E i x a) := by
    induction tr with
    | start => exact ⟨fun _ => rfl,fun h => (h rfl).elim⟩
    | @next y z b t _ g ih =>
      have hyz := hc.1 _ _ _ g
      constructor
      · rintro rfl
        have hb := only y hyz.symm b t (ih.2 hyz.symm) (reverse (direct_move g))
        rw [hb,Int.units_mul_self]
      · intro hiz
        by_cases hiy : i = y
        · rw [ih.1 hiy,one_mul,hiy]; exact direct_move g
        exact triangle hiy hyz hiz (ih.2 hiy) (direct_move g)
  exact bad ((walk j s (hc.2 i j s)).2 ne)

end
end RulingTrace
