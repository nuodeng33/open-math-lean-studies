import Ch6Upper.SevenFlagRawHistory
import Ch6Upper.SevenFlagOriginalGeneric

/-! The seven-product sieve on the actual coefficient vector.
A single rational exceptional polynomial separates every discarded history. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit AlgebraicBoundary
open Ch6Upper.GenericFiniteFibers
noncomputable section

theorem seven_forbidden_relation (r : ℕ) (hr : r = 43 ∨ 44 < r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ y ∈ exactOutputs 7 r, MvPolynomial.aeval y q = (0 : ℝ) := by
  have hx : ¬ NoIdentity 7 r := by
    rcases hr with rfl | h
    · exact noIdentity_seven_43_false
    · exact noIdentity_seven_above44_false h
  unfold NoIdentity at hx
  push Not at hx
  obtain ⟨q,hvan,hne⟩ := hx
  exact ⟨q,hne,hvan⟩

def Produces (es : List Edge) (y : Fin 45 → ℝ) : Prop :=
  ∃ (V : Space ℝ) (p : ℝ[X]), RawHistory V es ∧ es.length ≤ 7 ∧ p ∈ V ∧
    p.natDegree = 44 ∧ ∀ j : Fin 45, y j = p.coeff j.val

theorem exact_has_raw_history {y : Fin 45 → ℝ} (h : y ∈ exactOutputs 7 44) :
    ∃ es, Produces es y := by
  obtain ⟨_,p,n,hn,run,hd,hc⟩ := h
  obtain ⟨W,xs,hw,hlen,hp⟩ := RawHistory.start.readout run
  exact ⟨xs,W,p,hw,by simp at hlen; omega,hp,hd,hc⟩

theorem rational_locus_open_dense (Q : MvPolynomial (Fin 45) ℚ) (hQ : Q ≠ 0) :
    IsOpen {y : Fin 45 → ℝ | MvPolynomial.aeval y Q ≠ 0} ∧
    Dense {y : Fin 45 → ℝ | MvPolynomial.aeval y Q ≠ 0} := by
  have hn : MvPolynomial.map (algebraMap ℚ ℝ) Q ≠ 0 := by
    intro h
    exact hQ ((MvPolynomial.map_injective _ (RingHom.injective (algebraMap ℚ ℝ)))
      (by simpa only [map_zero] using h))
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using isOpen_and_dense_nonzero_locus hn

/-- Proposition 6.5. The exclusions at 43 and above 44 are unconditional.
At 44 the conclusion ranges over all productive gate sequences, including
all choices of representatives of the successive new pivot lines. -/
theorem published_seven_sieve :
    (∀ r : ℕ, r = 43 ∨ 44 < r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ y ∈ exactOutputs 7 r, MvPolynomial.aeval y q = (0 : ℝ)) ∧
    ∃ Q : MvPolynomial (Fin 45) ℚ, Q ≠ 0 ∧
      IsOpen {y : Fin 45 → ℝ | MvPolynomial.aeval y Q ≠ 0} ∧
      Dense {y : Fin 45 → ℝ | MvPolynomial.aeval y Q ≠ 0} ∧
      ∀ y : Fin 45 → ℝ, MvPolynomial.aeval y Q ≠ 0 →
        (y ∈ exactOutputs 7 44 → Produces onlyPath y) ∧
        ∀ es, Produces es y →
          es = [(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20),(24,20,44)] := by
  obtain ⟨Q,hQ,h⟩ := every_actual_seven_path
  obtain ⟨op,dn⟩ := rational_locus_open_dense Q hQ
  refine ⟨seven_forbidden_relation,Q,hQ,op,dn,?_⟩
  intro y hy
  have one (es) (he : Produces es y) : es = onlyPath := by
    obtain ⟨V,p,hr,hlen,hp,hd,hc⟩ := he
    obtain ⟨s,tr,rfl⟩ := hr.normalized
    rw [funext hc] at hy
    exact (h V s p tr hlen hp hd hy).1
  refine ⟨?_,one⟩
  intro hit
  obtain ⟨es,he⟩ := exact_has_raw_history hit
  exact one es he ▸ he

#print axioms seven_forbidden_relation
#print axioms exact_has_raw_history
#print axioms published_seven_sieve
end
end MF25.SevenFlag
