module
public import BReflection.TransferFamily
public import Mathlib.Algebra.MvPolynomial.Eval
@[expose] public section
namespace MultiplicationBudget.BReflection

/-- Membership in an original raw ideal implies vanishing in every residue algebra
whose actual coordinates kill the original input polynomials. -/
theorem rawIdeal_eval_zero {A : Type*} [CommRing A] {p n uFuel : ℕ}
    [Algebra (ZMod p) A] (raws : List ℕ) (x : ℕ → A)
    (hraw : ∀ raw ∈ raws, evalSPoly n x (unpackSPoly uFuel raw) = 0)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P ∈ rawIdeal p n uFuel raws) :
    MvPolynomial.aeval (fun i : Fin n => x i.val) P = 0 := by
  let e : MvPolynomial (Fin n) (ZMod p) →+* A :=
    (MvPolynomial.aeval (fun i : Fin n => x i.val)).toRingHom
  have hker : rawIdeal p n uFuel raws ≤ RingHom.ker e := by
    unfold rawIdeal
    apply Ideal.span_le.mpr
    rintro f ⟨raw, hr, rfl⟩
    change MvPolynomial.aeval (fun i : Fin n => x i.val) (spolyToMvPoly p n (unpackSPoly uFuel raw)) = 0
    rw [aeval_spolyToMvPoly]
    exact hraw raw hr
  exact hker hP

theorem rawIdeal_unit_no_solution {A : Type*} [CommRing A] [Nontrivial A] {p n uFuel : ℕ}
    [Algebra (ZMod p) A] (raws : List ℕ) (x : ℕ → A)
    (hraw : ∀ raw ∈ raws, evalSPoly n x (unpackSPoly uFuel raw) = 0)
    (hunit : (1 : MvPolynomial (Fin n) (ZMod p)) ∈ rawIdeal p n uFuel raws) : False := by
  have h := rawIdeal_eval_zero raws x hraw hunit
  rw [map_one] at h
  exact one_ne_zero h

/-- The elementwise evaluation identity transports exact normalized integral
polynomial equations through a genuine residue quotient map. There is no
inference from one modular specialization directly to characteristic zero. -/
theorem residue_equation_eval_zero {R A : Type*} [CommRing R] [CommRing A]
    (ρ : R →+* A) {n : ℕ} (P : MvPolynomial (Fin n) R) (x : Fin n → R)
    (h : MvPolynomial.eval x P = 0) :
    MvPolynomial.eval (ρ ∘ x) (MvPolynomial.map ρ P) = 0 := by
  rw [← MvPolynomial.map_eval, h, map_zero]

#print axioms rawIdeal_eval_zero
#print axioms rawIdeal_unit_no_solution
#print axioms residue_equation_eval_zero
end MultiplicationBudget.BReflection
