import PolarJetDifferential

namespace PolarJet

variable {R V U I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U]

def denom (S : Finset I) (s : I → R) :=
  S.sup (fun i => Ideal.span ({s i} : Set R))

def numSteps (h q : ℕ) := h*(q-1)+2

theorem fraction_vanish (S : Finset I) (s : I → R) (r : ℕ)
    (Q : V →ₗ[R] U) (hole : ∀ i ∈ S, ∀ x, Q ((s i)^(r+1) • x) = 0)
    {x : V} (hx : x ∈ multiples ((denom S s)^(S.card*r+1)) V) :
    Q x = 0 := by
  suffices h : multiples ((denom S s)^(S.card*r+1)) V ≤ Q.ker from h hx
  apply Submodule.smul_le.mpr
  intro a ha y _
  change a ∈ clearing Q.ker y
  have h : S.sup (fun i => Ideal.span ({s i ^ (r+1)} : Set R)) ≤ clearing Q.ker y := by
    apply Finset.sup_le
    intro i hi
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hole i hi y)
  exact h (singletons s S r ha)

theorem wedge_num (S : Finset I) (s : I → R) (r : ℕ)
    (D : R →+ V) (leibniz : ∀ x y, D (x*y) = x • D y + y • D x)
    {f : R} (hf : f ∈ (denom S s)^(numSteps S.card (r+1))) (a : V) :
    f • a + D f ∈ multiples ((denom S s)^(S.card*r+1)) V := by
  unfold numSteps at hf
  rw [Nat.add_sub_cancel] at hf
  apply (multiples _ V).add_mem
  · exact generated (Ideal.pow_le_pow_right (by omega) hf) _
  · exact lowering D leibniz _ (S.card*r+1) f hf

theorem fraction_zero (S : Finset I) (s : I → R) {q : ℕ} (hq : 0 < q)
    (Q : V →ₗ[R] U) (hole : ∀ i ∈ S, ∀ x, Q ((s i)^q • x) = 0)
    (D : R →+ V) (leibniz : ∀ x y, D (x*y) = x • D y + y • D x)
    {f : R} (hf : f ∈ (denom S s)^(numSteps S.card q)) (a : V) :
    Q (f • a + D f) = 0 := by
  cases q with
  | zero => omega
  | succ r =>
    exact fraction_vanish S s r Q hole (wedge_num S s r D leibniz hf a)

end PolarJet
