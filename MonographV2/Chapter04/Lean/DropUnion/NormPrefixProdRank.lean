module
public import DropUnion.ActualPartnerLimit
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def normBasis6 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Fin 6 → ℝ[X] :=
  ![1,normX s u,normS s u,normQ s u,normH s u,normT s u]

def normProdBasis17 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Fin 17 → ℝ[X] :=
  ![1,normX s u,normS s u,normQ s u,normH s u,normT s u,
    normT s u^2,normT s u*normH s u,normT s u*normQ s u,normT s u*normS s u,normT s u*normX s u,
    normH s u^2,normH s u*normS s u,normH s u*normX s u,
    normQ s u*normS s u,normQ s u*normX s u,normS s u*normX s u]

def normRank17Span (s : Rank32.Shape) (u : Fin 25 → ℝ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (normProdBasis17 s u))

lemma normBasis6_agrees (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 6) :
    normBasis6 s u i=normPolyBasis25 s u (Fin.castLE (by decide) i) := by
  cases s <;> fin_cases i <;> rfl

lemma normPrefixPoly6_eq_span (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normPrefixPoly6 s u=Submodule.span ℝ (Set.range (normBasis6 s u)) := by
  have he : {P | ∃ i : Fin 8,i.val < 6 ∧ P=normPolyBasis25 s u i}=Set.range (normBasis6 s u) := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i.val,hi⟩,normBasis6_agrees s u ⟨i.val,hi⟩⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.castLE (by decide) i,i.isLt,normBasis6_agrees s u i⟩
  unfold normPrefixPoly6
  rw [he]

lemma normX_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) : normX s u=X := by cases s <;> rfl
lemma normS_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) : normS s u=X*X := by cases s <;> rfl
lemma normQ_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normQ s u=X^4+C (u 0)*X^3 := by cases s <;> rfl
lemma normH_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normH s u=normQ s u*normQ s u+C (u 1)*(normS s u*normQ s u)+C (u 2)*(normX s u*normQ s u)+C (u 3)*X^3 := by
  cases s <;> rfl
lemma normT_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normT s u=(normQ s u+C (u 4)*normX s u+C (u 5)*normS s u)*
      (normH s u+C (u 6)*normX s u+C (u 7)*normS s u+C (u 8)*normQ s u) := by
  cases s <;> rfl

lemma rank17_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 17) :
    normProdBasis17 s u i∈normRank17Span s u := Submodule.subset_span ⟨i,rfl⟩

lemma normS_sq_relation (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normS s u*normS s u=normQ s u-C (u 0)*(normS s u*normX s u) := by
  rw [normS_eq,normQ_eq,normX_eq]; ring

lemma normQ_sq_relation (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normQ s u*normQ s u=normH s u-C (u 1)*(normS s u*normQ s u)-
      C (u 2)*(normX s u*normQ s u)-C (u 3)*(normS s u*normX s u) := by
  rw [normH_eq,normX_eq,normS_eq]
  ring

lemma normHQ_relation (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normH s u*normQ s u =
      normT s u-C (u 4)*(normH s u*normX s u)-C (u 5)*(normH s u*normS s u)-
      C (u 6)*(normQ s u*normX s u)-C (u 7)*(normQ s u*normS s u)-
      C (u 8)*(normQ s u*normQ s u)-C (u 4*u 6)*normS s u-
      C (u 4*u 7+u 5*u 6)*(normS s u*normX s u)-
      C (u 4*u 8)*(normQ s u*normX s u)-
      C (u 5*u 7)*(normS s u*normS s u)-C (u 5*u 8)*(normQ s u*normS s u) := by
  rw [normT_eq,normX_eq,normS_eq]
  simp only [map_add,map_mul]
  ring

lemma normProd_pair_mem17 (s : Rank32.Shape) (u : Fin 25 → ℝ) (i j : Fin 6) :
    normBasis6 s u i*normBasis6 s u j∈normRank17Span s u := by
  let V := normRank17Span s u
  have hS2 : normS s u*normS s u∈V := by
    rw [normS_sq_relation,←poly_smul]
    exact Submodule.sub_mem _ (rank17_mem s u 3) (Submodule.smul_mem _ _ (rank17_mem s u 16))
  have hQ2 : normQ s u*normQ s u∈V := by
    rw [normQ_sq_relation,mul_comm (normS s u) (normQ s u),mul_comm (normX s u) (normQ s u),
      ←poly_smul,←poly_smul,←poly_smul]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (rank17_mem s u 4)
      (Submodule.smul_mem _ _ (rank17_mem s u 14))) (Submodule.smul_mem _ _ (rank17_mem s u 15)))
      (Submodule.smul_mem _ _ (rank17_mem s u 16))
  have hHQ : normH s u*normQ s u∈V := by
    rw [normHQ_relation,←poly_smul,←poly_smul,←poly_smul,←poly_smul,←poly_smul,
      ←poly_smul,←poly_smul,←poly_smul,←poly_smul,←poly_smul]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.sub_mem _ (rank17_mem s u 5)
          (Submodule.smul_mem _ _ (rank17_mem s u 13))) (Submodule.smul_mem _ _ (rank17_mem s u 12)))
        (Submodule.smul_mem _ _ (rank17_mem s u 15))) (Submodule.smul_mem _ _ (rank17_mem s u 14)))
        (Submodule.smul_mem _ _ hQ2)) (Submodule.smul_mem _ _ (rank17_mem s u 2)))
        (Submodule.smul_mem _ _ (rank17_mem s u 16))) (Submodule.smul_mem _ _ (rank17_mem s u 15)))
        (Submodule.smul_mem _ _ hS2)) (Submodule.smul_mem _ _ (rank17_mem s u 14))
  have hXX : normX s u*normX s u=normS s u := by rw [normX_eq,normS_eq]
  have hb : ∀ k : Fin 17,normProdBasis17 s u k∈V := rank17_mem s u
  change normBasis6 s u i*normBasis6 s u j∈V
  fin_cases i <;> fin_cases j
  · change (1:ℝ[X])*(1:ℝ[X])∈V; rw [one_mul]; exact hb 0
  · change (1:ℝ[X])*normX s u∈V; rw [one_mul]; exact hb 1
  · change (1:ℝ[X])*normS s u∈V; rw [one_mul]; exact hb 2
  · change (1:ℝ[X])*normQ s u∈V; rw [one_mul]; exact hb 3
  · change (1:ℝ[X])*normH s u∈V; rw [one_mul]; exact hb 4
  · change (1:ℝ[X])*normT s u∈V; rw [one_mul]; exact hb 5
  · change normX s u*(1:ℝ[X])∈V; rw [mul_one]; exact hb 1
  · change normX s u*normX s u∈V; rw [hXX]; exact hb 2
  · change normX s u*normS s u∈V; rw [mul_comm]; exact hb 16
  · change normX s u*normQ s u∈V; rw [mul_comm]; exact hb 15
  · change normX s u*normH s u∈V; rw [mul_comm]; exact hb 13
  · change normX s u*normT s u∈V; rw [mul_comm]; exact hb 10
  · change normS s u*(1:ℝ[X])∈V; rw [mul_one]; exact hb 2
  · change normS s u*normX s u∈V; exact hb 16
  · change normS s u*normS s u∈V; exact hS2
  · change normS s u*normQ s u∈V; rw [mul_comm]; exact hb 14
  · change normS s u*normH s u∈V; rw [mul_comm]; exact hb 12
  · change normS s u*normT s u∈V; rw [mul_comm]; exact hb 9
  · change normQ s u*(1:ℝ[X])∈V; rw [mul_one]; exact hb 3
  · change normQ s u*normX s u∈V; exact hb 15
  · change normQ s u*normS s u∈V; exact hb 14
  · change normQ s u*normQ s u∈V; exact hQ2
  · change normQ s u*normH s u∈V; rw [mul_comm]; exact hHQ
  · change normQ s u*normT s u∈V; rw [mul_comm]; exact hb 8
  · change normH s u*(1:ℝ[X])∈V; rw [mul_one]; exact hb 4
  · change normH s u*normX s u∈V; exact hb 13
  · change normH s u*normS s u∈V; exact hb 12
  · change normH s u*normQ s u∈V; exact hHQ
  · change normH s u*normH s u∈V; rw [←sq]; exact hb 11
  · change normH s u*normT s u∈V; rw [mul_comm]; exact hb 7
  · change normT s u*(1:ℝ[X])∈V; rw [mul_one]; exact hb 5
  · change normT s u*normX s u∈V; exact hb 10
  · change normT s u*normS s u∈V; exact hb 9
  · change normT s u*normQ s u∈V; exact hb 8
  · change normT s u*normH s u∈V; exact hb 7
  · change normT s u*normT s u∈V; rw [←sq]; exact hb 6

/-- Actual uncentered normal prefix product space has at most the 17 original generating
directions. Valid for all real parameters, including the fourth-gate divisor. -/
theorem normPrefixProd6_le_17 (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normPrefixProd6 s u≤normRank17Span s u := by
  apply Submodule.span_le.mpr
  rintro P ⟨a,ha,b,hb,rfl⟩
  rw [normPrefixPoly6_eq_span s u] at ha hb
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨j,rfl⟩; exact normProd_pair_mem17 s u i j
    | zero => simp
    | add a b ha hb iha ihb => rw [mul_add]; exact Submodule.add_mem _ iha ihb
    | smul a x hx ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | zero => simp
  | add a b ha hb iha ihb => rw [add_mul]; exact Submodule.add_mem _ iha ihb
  | smul a x hx ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

#print axioms normPrefixProd6_le_17
end
end MultiplicationBudget.DropUnion
