module

public import TensorFrontiers.TR19.Hopf.NineCoefficient.Force
public import TensorFrontiers.TR19.FourNine.Rules

/-!
# Reducing the nine-variable coefficient to two choices per block

Within each of the four trilinear blocks the Z exponent is five. After
extracting it, the other two units go entirely to X or entirely to Y.
The six remaining characters already have two terms each.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.FourNine

open Borsuk Hopf Hopf.Many Hopf.FiveTest Hopf.NineCoefficient

namespace Blocks

def two (x y : Fin 9) (s : ℕ) (g : Exps 9 → Bit) (e : Exps 9) : Bit :=
  (if s ≤ e x then g (dropBy e s x) else 0) +
  (if s ≤ e y then g (dropBy e s y) else 0)

private theorem reduce_two {r : Rule 9} {s : ℕ} {e : Exps 9} {x y : Fin 9}
    (hxy : x ≠ y) (hx : r x = true) (hy : r y = true)
    (hrest : ∀ i, r i = true → s ≤ e i → i = x ∨ i = y) (g : Exps 9 → Bit) :
    step r s g e = two x y s g e := by
  let f : Fin 9 → Bit := fun i => if r i = true ∧ s ≤ e i then g (dropBy e s i) else 0
  have h (i : Fin 9) : f i = (if i = x then f x else 0) + (if i = y then f y else 0) := by
    by_cases hix : i = x
    · subst i
      simp [hxy]
    by_cases hiy : i = y
    · subst i
      simp [Ne.symm hxy]
    have hn : ¬(r i = true ∧ s ≤ e i) := fun hr =>
      (hrest i hr.1 hr.2).elim hix hiy
    simp [hix, hiy, f, hn]
  calc
    step r s g e = ∑ i, ((if i = x then f x else 0) + (if i = y then f y else 0)) :=
      Finset.sum_congr rfl fun i _ => h i
    _ = _ := by simp [Finset.sum_add_distrib, two, f, hx, hy]

theorem output (i : Fin 4) (L : List (Rule 9))
    (hL : ∀ r ∈ L, r (zi i) = false) (e : Exps 9) (he : e (zi i) = 5) :
    Many.coeff (seven (outputRule i) L) e =
      two 0 (yi i) 2 (Many.coeff L) (dropBy e 5 (zi i)) := by
  rw [force_fifth (outputRule i) (zi i) L (by simp [outputRule]) hL e he]
  apply reduce_two
  · exact (by decide : ∀ j : Fin 4, (0 : Fin 9) ≠ yi j) i
  · simp [outputRule]
  · simp [outputRule]
  intro j hj hs
  have hn : j ≠ zi i := by
    intro h
    subst j
    simp [dropBy, he] at hs
  simpa [outputRule, hn] using hj

theorem diagonal (i : Fin 6) (L : List (Rule 9)) :
    Many.coeff (dotRule i :: L) = two (yi (left i)) (yi (right i)) 1 (Many.coeff L) := by
  rw [single]
  funext e
  apply reduce_two
  · exact (by decide : ∀ j : Fin 6, yi (left j) ≠ yi (right j)) i
  · simp [dotRule]
  · simp [dotRule]
  intro j hj _
  simpa [dotRule] using hj

end Blocks
end TensorFrontiers.TR19.FourNine
