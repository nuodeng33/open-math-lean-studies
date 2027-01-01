import FiberLeray

namespace FiberTransfer

variable {V O D B C : Type*} [AddCommGroup V] [AddCommGroup O]
   [AddCommGroup D] [AddCommGroup C] [AddCommGroup B]

theorem repaired (cut : V →+ O) (ok : B →+ O) (bad : D →+ V)
    (obstruction : V →+ C) (p : V →+ V) (q : D →+ D)
    (pull : ∀ y, p (bad y) = p (bad (q y)))
    (supported : ∀ x, (∃ b, cut x = ok b) →
       ∃ y, obstruction (p x) = obstruction (p (bad y)))
    (resolved : ∀ y, obstruction (p (bad (q y))) = 0)
    (v : V) (fixed : p v = v) (lift : Function.Surjective ok) :
    obstruction v = 0 := by
  obtain ⟨y,hy⟩ := supported v (by
    obtain ⟨b,hb⟩ := lift (cut v)
    exact ⟨b, hb.symm⟩)
  rw [fixed, pull, resolved] at hy
  exact hy

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]

theorem glue (cut : V →+ O) (ok : B →+ O) (bad : D →+ V)
    (test : D →+ A) (lower : M →+ A)
    (out : V →+ C) (p : V →+ V) (q : D →+ D)
    (pull : ∀ y, p (bad y) = p (bad (q y)))
    (supported : ∀ x, (∃ b, cut x = ok b) →
       ∃ y, out (p x) = out (p (bad y)))
    (resolved : ∀ y, (∃ m, test y = lower m) → out (p (bad (q y))) = 0)
    (r : ℕ) (hr : 0 < r)
    (P : ℕ → O → Prop) (Q : ℕ → A → Prop)
    (ap : ∀ y, P 0 y) (tp : ∀ y, P (r+1) y → y = 0)
    (aq : ∀ y, Q 0 y) (tq : ∀ y, Q r y → y = 0)
    (good : ∀ i j, i+j=r+3 → 3≤j → ∀ y, P i y → ∃ z, P (i+1) (y-ok z))
    (edge : ∀ i j, i+j=r+1 → 2≤j → ∀ y, Q i y → ∃ z, Q (i+1) (y-lower z))
    (x : V) (hx : p x = x) :
    out x = 0 := by
  have pass1 : Function.Surjective ok := by
    refine leray P ok r (r+3) (by omega) ap tp ?_
    intro i j hij hj
    exact good i j hij (by omega)
  have pass2 : Function.Surjective lower := by
    refine leray Q lower (r-1) (r+1) (by omega) aq ?_ ?_
    · rw [show r-1+1 = r by omega]
      exact tq
    · intro i j hij hj
      exact edge i j hij (by omega)
  refine repaired cut ok bad out p q pull supported ?_ x hx pass1
  intro y
  obtain ⟨m,hm⟩ := pass2 (test y)
  exact resolved y ⟨m,hm.symm⟩

end FiberTransfer
