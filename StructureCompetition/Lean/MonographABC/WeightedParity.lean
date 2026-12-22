module

public import Std

@[expose] public section

/-!
# Involution reduction for a finite list of places

Source: ebd7f53001554bc0566b20fc881f3adabeaf2797,
MultiplicationBudget/degree32/synthesis/b-parity.md, lines 25–45.

This part concerns the weighted count on an already specified finite set.
Constructing the places in the ordered B chart, identifying their degrees,
and proving the required even masses remain separate obligations.
-/
set_option autoImplicit false

namespace MonographABC.WeightedParity

universe u
variable {α : Type u} [DecidableEq α]

private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def fixedWeight (σ : α → α) (w : α → Nat) (x : α) : Nat :=
  if σ x = x then w x else 0

/-- Weights in two-element orbits contribute an even integer. The domain
need only be stable under σ; no choice of orbit representatives is required. -/
theorem fixed_mass (σ : α → α) (w : α → Nat)
    (inv : ∀ x, σ (σ x) = x) (invariant : ∀ x, w (σ x) = w x)
    (xs : List α) (nd : xs.Nodup) (stable : ∀ x ∈ xs, σ x ∈ xs) :
    (xs.map w).sum % 2 = (xs.map (fixedWeight σ w)).sum % 2 := by
  match xs with
  | [] => rfl
  | a :: ys =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp nd
    have hsy : ∀ x ∈ ys, x ≠ σ a → σ x ∈ ys := by
      intro x hx hne
      rcases List.mem_cons.mp (stable x (List.mem_cons_of_mem _ hx)) with he | hm
      · exact False.elim (hne ((inv x).symm.trans (congrArg σ he)))
      · exact hm
    by_cases h : σ a = a
    · have rest := fixed_mass σ w inv invariant ys hy (by
        intro x hx
        exact hsy x hx (by intro e; exact ha ((e.trans h) ▸ hx)))
      have hh : fixedWeight σ w a = w a := ite_eq_left h
      simp only [List.map_cons, List.sum_cons, hh]
      omega
    · have hb := (List.mem_cons.mp (stable a (by simp))).resolve_left h
      have rest := fixed_mass σ w inv invariant (ys.erase (σ a)) (hy.erase _) (by
        intro x hx
        obtain ⟨hxne, hx'⟩ := hy.mem_erase_iff.mp hx
        apply hy.mem_erase_iff.mpr
        refine ⟨?_, hsy x hx' hxne⟩
        intro e
        have : x = a := by simpa only [inv] using congrArg σ e
        exact ha (this ▸ hx'))
      have hp := List.perm_cons_erase hb
      have hn : σ (σ a) ≠ σ a := by rw [inv]; exact Ne.symm h
      have hh : fixedWeight σ w a = 0 := ite_eq_right h
      have hh' : fixedWeight σ w (σ a) = 0 := ite_eq_right hn
      simp only [List.map_cons, List.sum_cons, perm_sum (hp.map w),
        perm_sum (hp.map (fixedWeight σ w)), hh, hh', invariant]
      omega
termination_by xs.length
decreasing_by
  · simp
  · rw [List.length_erase_of_mem hb]; simp; omega

/-- The weight for a closed place is its ramification index times
its residue degree. Neither factor may simply be suppressed. -/
theorem ef_mass (σ : α → α) (e f : α → Nat) (inv : ∀ x, σ (σ x) = x)
    (he : ∀ x, e (σ x) = e x) (hf : ∀ x, f (σ x) = f x)
    (xs : List α) (nd : xs.Nodup) (stable : ∀ x ∈ xs, σ x ∈ xs) :
    (xs.map (fun x => e x * f x)).sum % 2 =
      (xs.map (fixedWeight σ (fun x => e x * f x))).sum % 2 :=
  fixed_mass σ _ inv (by intro x; simp only [he, hf]) xs nd stable

/-- The isolated parity obligation; the two infinite masses need only
agree modulo two. No reference to the separate Y₁₀ pencil is needed. -/
theorem same_parity_iff (N d₀ d₀₀ I₁ I₂ : Nat)
    (first : N % 2 = (d₀ + I₁) % 2)
    (second : d₀ % 2 = (d₀₀ + I₂) % 2)
    (twist : d₀₀ % 2 = 0) :
    N % 2 = 0 ↔ I₁ % 2 = I₂ % 2 := by
  omega

#print axioms perm_sum
#print axioms fixedWeight
#print axioms fixed_mass
#print axioms ef_mass
#print axioms same_parity_iff

end MonographABC.WeightedParity
