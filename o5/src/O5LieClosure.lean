module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-! A finite Lie-derivative closure for polynomial vector fields. This
is the algebraic part of a possible O5 degenerate endpoint proof; it
does not prove the original trajectory admits the polynomial lift. -/
open Filter Set MvPolynomial
open scoped BigOperators
namespace MAIS.O5Lie
noncomputable section

theorem next_lie_in_span {R : Type*} [CommRing R] [IsNoetherianRing R] (q : ℕ → R) :
    ∃ (n : ℕ) (c : Fin (n+1) → R), q (n+1) = ∑ j : Fin (n+1), c j * q j := by
  let chain : ℕ →o Submodule R R := ⟨fun n =>
    Ideal.span (Set.range fun j : Fin (n+1) => q j), by
      intro m n h
      apply Ideal.span_mono
      rintro r ⟨j,rfl⟩
      exact ⟨⟨j,by have := j.isLt; omega⟩,rfl⟩⟩
  obtain ⟨n,hn⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R)) chain
  have he : q (n+1) ∈ chain (n+1) :=
    Ideal.subset_span ⟨⟨n+1,by omega⟩,rfl⟩
  rw [← hn _ (Nat.le_succ n)] at he
  change q (n+1) ∈ Ideal.span (Set.range fun j : Fin (n+1) => q j) at he
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  exact ⟨n,c,hc.symm⟩

variable {ι : Type*}
abbrev Poly := MvPolynomial ι ℝ

def Lie (F : ι → MvPolynomial ι ℝ) :
    Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) :=
  MvPolynomial.mkDerivation ℝ F

def jet (F : ι → MvPolynomial ι ℝ) (Q : MvPolynomial ι ℝ) : ℕ → MvPolynomial ι ℝ
  | 0 => Q
  | n+1 => Lie F (jet F Q n)

theorem finite_lie_closure [Finite ι] (F : ι → MvPolynomial ι ℝ) (Q : MvPolynomial ι ℝ) :
    ∃ (n : ℕ) (c : Fin (n+1) → MvPolynomial ι ℝ), jet F Q (n+1) =
      ∑ j : Fin (n+1), c j * jet F Q j :=
  by
    letI : IsNoetherianRing ℝ := ⟨fun S => by
      have h := Ideal.eq_bot_or_top (S : Ideal ℝ)
      rcases h with h | h
      · change S = ⊥ at h
        simpa [h] using (Submodule.fg_bot : (⊥ : Submodule ℝ ℝ).FG)
      · change S = ⊤ at h
        rw [h]
        exact ⟨{1},by simp⟩⟩
    exact next_lie_in_span (jet F Q)

theorem lie_chain_rule (F : ι → MvPolynomial ι ℝ)
    (x : ℝ → ι → ℝ) (Q : MvPolynomial ι ℝ)
    {t : ℝ} (h : ∀ i, HasDerivAt (fun s => x s i) (MvPolynomial.eval (x t) (F i)) t) :
    HasDerivAt (fun s => MvPolynomial.eval (x s) Q)
      (MvPolynomial.eval (x t) (Lie F Q)) t := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simpa [Lie] using hasDerivAt_const t r
  | add p q hp hq =>
    have H := HasDerivAt.add hp hq
    convert H using 1
    · funext s; exact map_add (MvPolynomial.eval (x s)) p q
    · simp [Lie]
  | mul_X p i hp =>
    have H := HasDerivAt.mul hp (h i)
    convert H using 1
    · funext s; simp
    · simp [Lie, Derivation.leibniz, mul_comm, add_comm]

theorem jet_chain_rule (F : ι → MvPolynomial ι ℝ)
    (x : ℝ → ι → ℝ) (Q : MvPolynomial ι ℝ) (n : ℕ)
    {t : ℝ} (h : ∀ i, HasDerivAt (fun s => x s i) (MvPolynomial.eval (x t) (F i)) t) :
    HasDerivAt (fun s => MvPolynomial.eval (x s) (jet F Q n))
      (MvPolynomial.eval (x t) (jet F Q (n+1))) t :=
  lie_chain_rule F x _ h

end
end MAIS.O5Lie
#print axioms MAIS.O5Lie.finite_lie_closure
#print axioms MAIS.O5Lie.jet_chain_rule
