module

public import LogRank.LiftSchedule
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Finitely many base points span all trimmed evaluations.
Distinct values of a single tag determine the value at the untagged point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet

theorem enough_points (Z : Type) [Fintype Z] (k d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (A : J → Z → ℝ), ∀ z : Z → ℝ,
      Jet.trimEval (d := d) k z ∈
        Submodule.span ℝ (Set.range fun i => Jet.trimEval (d := d) k (A i)) := by
  let V := Jet.trimEval (Z := Z) (d := d) k
  obtain ⟨f, hf, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range V)
  have hp : ∀ i, ∃ z, V z = f i := hf
  choose A hA using hp
  refine ⟨_, inferInstance, A, fun z => ?_⟩
  have h : (fun i => Jet.trimEval (d := d) k (A i)) = f := funext hA
  rw [h, he]
  exact Submodule.subset_span ⟨z, rfl⟩

section

variable {Z J : Type} [DecidableEq J]

private def tagLetter (a : Z → ℝ) (j : J) : Z ⊕ J → Polynomial ℝ :=
  Sum.elim (fun z => Polynomial.C (a z)) (Pi.single j Polynomial.X)

private theorem tag_eval (a : Z → ℝ) (j : J) (x : ℝ) :
    Polynomial.eval x ∘ tagLetter a j = Sum.elim a (Pi.single j x) := by
  funext i
  cases i with
  | inl z => simp [tagLetter]
  | inr i =>
    by_cases h : i = j
    · simp [tagLetter, h]
    simp [tagLetter, Pi.single_eq_of_ne h]

private theorem tag_degree (a : Z → ℝ) (j : J) (l : List (Z ⊕ J)) :
    (l.map (tagLetter a j)).prod.natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : (tagLetter a j i).natDegree ≤ 1 := by
      cases i with
      | inl z => simp [tagLetter]
      | inr i =>
        by_cases he : i = j
        · simp [tagLetter, he]
        simp [tagLetter, Pi.single_eq_of_ne he]
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add h ih).trans_eq (Nat.add_comm 1 _))

end

theorem tag_interpolate {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
    {k d : ℕ} {w : Fin (k + 1) → ℝ}
    (hw : Function.Injective w) (a : Z → ℝ) (j : J) {p : Jet.Key (Z ⊕ J) d → ℝ}
    (hp : Jet.DegreeLE p k)
    (hz : ∀ i, Jet.eval (Sum.elim a (Pi.single j (w i))) ⬝ᵥ p = 0) :
    Jet.eval (Sum.elim a (0 : J → ℝ)) ⬝ᵥ p = 0 := by
  let f : Polynomial ℝ := ∑ v, Polynomial.C (p v) * (v.val.map (tagLetter a j)).prod
  have he (x : ℝ) : f.eval x = Jet.eval (Sum.elim a (Pi.single j x)) ⬝ᵥ p := by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_list_prod, List.map_map, tag_eval, dotProduct, Jet.eval]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hd : f.natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro v _
    rcases le_or_gt v.val.length k with h | h
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((tag_degree a j _).trans h)
    simp [hp v h]
  have hf : f = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hw
    (fun i => (he (w i)).trans (hz i)) (by rw [Fintype.card_fin]; omega)
  simpa [hf] using (he 0).symm

end LogRank.NilTest
