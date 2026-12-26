import Ch6Upper.SevenFlagTraceSpecialize
import Ch6Upper.SevenFlagObstruction

/-! One rational exceptional locus for *all* actual discrete trails.
The intermediate prime-ideal argument works directly on the family of
real outputs of a prescribed trail, preserving its full list of edges. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds AlgebraicBoundary
noncomputable section

def outputsOnPath (es : List Edge) : Set (Fin 45 → ℝ) :=
  {y | ∃ (V : Space ℝ) (p : ℝ[X]), Follows es V ∧ p ∈ V ∧
    p.natDegree = 44 ∧ ∀ j : Fin 45, y j = p.coeff j.val}

theorem independent_path_family (es : List Edge)
    (h : ∀ q : MvPolynomial (Fin 45) ℚ,
      (∀ y ∈ outputsOnPath es, MvPolynomial.aeval y q = 0) → q = 0)
    (hlen : (replayEdges es).path.length ≤ 7) :
    (replayEdges es).path = onlyPath ∧ (replayEdges es).loss = 6 := by
  let ι := ↥(outputsOnPath es)
  let x := fun i : ι => i.val
  have hi := independent_functions x (fun q g => h q (fun y hy => g ⟨y, hy⟩))
  obtain ⟨K,hfield,hzero,φ,hφ⟩ := independent_field hi
  have ne : Nonempty ι := by
    by_contra hempty
    exact (pointwise_unit φ (a := 0) (fun i => (hempty ⟨i⟩).elim)) (map_zero φ)
  obtain ⟨i₀⟩ := ne
  choose V p hpath hp hd hc using fun i : ι => i.property
  obtain ⟨W, hw, tr⟩ := Follows.specialize φ i₀ hpath
  obtain ⟨P, hP, tracks⟩ := hw p hp
  have hAI : AlgebraicIndependent ℚ (fun j : Fin 45 => P.coeff j.val) := by
    have eq (j : Fin 45) : P.coeff j.val = φ (fun i => x i j) := by
      rw [tracks]
      exact congrArg φ (funext fun i => (hc i j).symm)
    rwa [funext eq]
  exact tr.independent_path hlen hP (tracked_degree tracks hd) hAI

theorem path_relation_or_survivor (es : List Edge) :
    ∃ q : MvPolynomial (Fin 45) ℚ, q ≠ 0 ∧
      ∀ y ∈ outputsOnPath es, MvPolynomial.aeval y q ≠ 0 →
      (replayEdges es).path.length ≤ 7 →
      (replayEdges es).path = onlyPath ∧ (replayEdges es).loss = 6 := by
  classical
  by_cases h : ∀ q : MvPolynomial (Fin 45) ℚ,
      (∀ y ∈ outputsOnPath es, MvPolynomial.aeval y q = 0) → q = 0
  · exact ⟨1, one_ne_zero, fun _ _ _ => independent_path_family es h⟩
  push Not at h
  obtain ⟨q, hq, hn⟩ := h
  exact ⟨q, hn, fun y hy hne => (hne (hq y hy)).elim⟩

attribute [local irreducible] allEdges

/-- A common rational obstruction for the discarded histories in
Proposition 6.5, including productive histories with fewer than seven steps. -/
theorem every_actual_seven_path :
    ∃ Q : MvPolynomial (Fin 45) ℚ, Q ≠ 0 ∧
      ∀ (V : Space ℝ) (s : State) (p : ℝ[X]), ActualTrail V s →
        s.path.length ≤ 7 → p ∈ V → p.natDegree = 44 →
        MvPolynomial.aeval (fun j : Fin 45 => p.coeff j.val) Q ≠ 0 →
        s.path = onlyPath ∧ s.loss = 6 := by
  classical
  choose q hn hq using path_relation_or_survivor
  let S := (Finset.range 8).biUnion allEdges
  refine ⟨∏ es ∈ S, q es, Finset.prod_ne_zero_iff.mpr (fun es _ => hn es), ?_⟩
  intro V s p tr hlen hp hd hne
  obtain ⟨es, hf, hes, hm⟩ := tr.enumerated
  have hmem : es ∈ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨s.path.length, Nat.lt_succ_of_le hlen, hm⟩
  rw [map_prod] at hne
  have hev := Finset.prod_ne_zero_iff.mp hne es hmem
  have hy : (fun j : Fin 45 => p.coeff j.val) ∈ outputsOnPath es :=
    ⟨V,p,hf,hp,hd,fun _ => rfl⟩
  have he := hq es _ hy hev
  rw [hes] at he
  exact he hlen

#print axioms independent_path_family
#print axioms every_actual_seven_path
end
end MF25.SevenFlag
