import FirstPoleTiedSubring
import FirstPoleTiedEndTurn

/-! A sum of integral monomials is small if every monomial uses a small coordinate. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def vanishingAtT (l : List Term) := l.all fun t => decide (∃ i,i≠6 ∧ t.e i≠0)

theorem at_t_zero (l : List Term) (h : vanishingAtT l=true)
    (w : Fin 11 → K) (hw : ∀ i,i≠6 → w i=0) : evalTerms l w=0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [vanishingAtT,List.all_cons,Bool.and_eq_true] at h
    obtain ⟨i,hi,ne⟩ := of_decide_eq_true h.1
    have he : termEval w t=0 := by
      unfold termEval
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hw i hi,zero_pow ne]),mul_zero]
    change termEval w t+evalTerms l w=0
    rw [he,ih h.2,zero_add]

theorem at_t_small (V : Valuation K Γ) (l : List Term) (h : vanishingAtT l=true)
    (w : Fin 11 → K) (t : w 6=1) (hw : ∀ i,i≠6 → V (w i)<1) :
    V (evalTerms l w)<1 := by
  let A := V.valuationSubring
  have bound (i : Fin 11) : V (w i)≤1 := by
    by_cases e : i=6
    · rw [e,t,map_one]
    exact (hw i e).le
  let z : Fin 11 → A := fun i => ⟨w i,bound i⟩
  have h0 : residue A (evalTerms l z)=0 := by
    rw [evalTerms_map]
    apply at_t_zero l h
    intro i hi
    exact (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr (hw i hi))
  have small := (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff _).mp h0)
  change V (A.subtype (evalTerms l z))<1 at small
  rw [evalTerms_map] at small
  exact small

#print axioms at_t_zero
#print axioms at_t_small
end
end MultiplicationBudget.BReflection.Balanced.Blowup
