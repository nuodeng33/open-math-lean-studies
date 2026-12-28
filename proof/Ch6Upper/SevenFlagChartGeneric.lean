module
public import Ch6Upper.SevenFlagModel45
public import Ch6Upper.SevenFlagIndependentDense
public import Ch6Upper.RationalTypicalIdentity

@[expose] public section
namespace MF25.SevenFlag
open Set MvPolynomial MultiplicationBudget
open Ch6Upper.TypicalCost
open StructureCompetition.RealProjection
noncomputable section

abbrev ChartIndex := Fin 45 ⊕ Fin 45
def flag44HasChart (y : Fin 45 → ℝ) : Prop :=
  ∃ x : Fin 45 → ℝ, flag44Lambda x ≠ 0 ∧ x 26 ≠ 0 ∧
    ∀ i, flag44Values x i = y i

def flag44GraphPolynomial (i : Fin 45) : MvPolynomial ChartIndex ℚ :=
  flag44Values (fun k => X (Sum.inr k)) i - X (Sum.inl i)

def flag44GraphLambda : MvPolynomial ChartIndex ℚ :=
  flag44Lambda (fun k => X (Sum.inr k))

attribute [local irreducible] flag44Parts flag44Values flag44Lambda

theorem flag44_graph_eval (u : ChartIndex → ℝ) (i : Fin 45) :
    aeval u (flag44GraphPolynomial i) =
      flag44Values (fun k => u (Sum.inr k)) i - u (Sum.inl i) := by
  let P := fun (a : MvPolynomial ChartIndex ℚ) (b : ℝ) => aeval u a = b
  have h0 : P 0 0 := map_zero _
  have h1 : P 1 1 := map_one _
  have hn : P (-1) (-1) := by simp [P]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h h'
    unfold P at *
    rw [map_add,h,h']
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h h'
    unfold P at *
    rw [map_mul,h,h']
  have he : ∀ k : Fin 45, P (X (Sum.inr k)) (u (Sum.inr k)) := by intro k; simp [P]
  have h := flag44Values_rel P h0 h1 hn ha hm _ _ he i
  unfold P at h
  rw [flag44GraphPolynomial,map_sub,aeval_X,h]

theorem flag44_graph_lambda_eval (u : ChartIndex → ℝ) :
    aeval u flag44GraphLambda = flag44Lambda (fun k => u (Sum.inr k)) := by
  let P := fun (a : MvPolynomial ChartIndex ℚ) (b : ℝ) => aeval u a = b
  have h0 : P 0 0 := map_zero _
  have h1 : P 1 1 := map_one _
  have hn : P (-1) (-1) := by simp [P]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h h'
    unfold P at *
    rw [map_add,h,h']
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h h'
    unfold P at *
    rw [map_mul,h,h']
  have he : ∀ k : Fin 45, P (X (Sum.inr k)) (u (Sum.inr k)) := by intro k; simp [P]
  exact flag44Lambda_rel P h0 h1 hn ha hm _ _ he

def flag44ChartGraph (u : ChartIndex → ℝ) : Prop :=
  aeval u flag44GraphLambda ≠ 0 ∧ aeval u (X (Sum.inr 26) : MvPolynomial ChartIndex ℚ) ≠ 0 ∧
    ∀ i : Fin 45, aeval u (flag44GraphPolynomial i) = 0

theorem flag44ChartGraph_semi : RatSemi flag44ChartGraph := by
  classical
  let S : Finset (MvPolynomial ChartIndex ℚ) :=
    insert flag44GraphLambda (insert (X (Sum.inr 26))
      (Finset.univ.image flag44GraphPolynomial))
  refine ⟨S,?_⟩
  intro x y h
  unfold flag44ChartGraph
  apply and_congr (not_congr (h _ (Finset.mem_insert_self _ _)).zero)
  apply and_congr (not_congr (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).zero)
  apply forall_congr'
  intro i
  exact (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).zero

theorem flag44HasChart_semi : RatSemi flag44HasChart := by
  apply (flag44ChartGraph_semi.exists_fin 45).congr
  intro y
  unfold flag44HasChart
  apply exists_congr
  intro x
  simp only [flag44ChartGraph,flag44_graph_eval,flag44_graph_lambda_eval,
    aeval_X,Sum.elim_inr,Sum.elim_inl,sub_eq_zero]

/-- An actual output without a guarded normal-form chart lies in one rational
algebraic exceptional locus when all independent targets have that chart.
No finite sample, chart-surjectivity, or pointwise choice of obstruction is used. -/
theorem flag44_rational_generic_chart
    (h : ∀ y : Fin 45 → ℝ, AlgebraicIndependent ℚ y →
      y ∈ AlgebraicBoundary.exactOutputs 7 44 → flag44HasChart y) :
    ∃ q : MvPolynomial (Fin 45) ℚ, q ≠ 0 ∧ ∀ y : Fin 45 → ℝ,
      aeval y q ≠ 0 → y ∈ AlgebraicBoundary.exactOutputs 7 44 → flag44HasChart y := by
  let S : Set (Fin 45 → ℝ) := {y | y ∈ AlgebraicBoundary.exactOutputs 7 44 ∧ ¬flag44HasChart y}
  have hs : RatSemi (fun y => y ∈ S) :=
    (actual_exact_ratSemi 7 44).and flag44HasChart_semi.neg
  have he : ¬ (interior S).Nonempty := by
    intro hn
    obtain ⟨y,hy,hi⟩ := (dense_rationally_independent_real_coefficients 45).inter_open_nonempty
      (interior S) isOpen_interior hn
    have hS := interior_subset hy
    exact hS.2 (h y hi hS.1)
  obtain ⟨q,hq,hzero⟩ := rational_obstruction hs he
  refine ⟨q,hq,?_⟩
  intro y hny hy
  by_contra hn
  exact hny (hzero y ⟨hy,hn⟩)

#print axioms flag44HasChart_semi
#print axioms flag44_rational_generic_chart
end
end MF25.SevenFlag
