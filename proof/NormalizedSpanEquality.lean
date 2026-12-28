module
public import MatrixCertificates.MultiplicationNormalizedFactors
@[expose] public section
namespace MultiplicationBudget.Normal
open Polynomial
noncomputable section
variable {K:Type*} [Field K]

/-- The full equality in the published Lemma 1.14, when both normalizing
scalars are nonzero. No program registers or earlier span are removed. -/
theorem normalized_product_span_eq {bs : List K[X]} {u v : K[X]} {i j : ℕ}
    (hi : i≤bs.length) (hj:j≤bs.length) (a b c d:K) (xs ys:List K)
    (hu:u=C a+b • factor bs i xs) (hv:v=C c+d • factor bs j ys)
    (hb:b≠0) (hd:d≠0) :
    spanList bs ⊔ Submodule.span K {u*v} =
      spanList (factor bs i xs*factor bs j ys::bs) := by
  apply le_antisymm (include_product hi hj a b c d xs ys hu hv)
  let S := spanList bs ⊔ Submodule.span K {u*v}
  let f := factor bs i xs
  let g := factor bs j ys
  have hf : f∈S := Submodule.mem_sup_left (factor_mem bs i hi xs)
  have hg : g∈S := Submodule.mem_sup_left (factor_mem bs j hj ys)
  have hC : C (a*c)∈S := Submodule.mem_sup_left (c_mem bs (a*c))
  have huv : u*v∈S := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have he : u*v=C (a*c)+(a*d) • g+(b*c) • f+(b*d) • (f*g) := by
    rw [hu,hv]
    dsimp [f,g]
    rw [map_mul]
    simp only [smul_eq_C_mul,map_mul]
    ring
  have hw : (b*d) • (f*g)∈S := by
    have hsum : C (a*c)+(a*d) • g+(b*c) • f∈S :=
      S.add_mem (S.add_mem hC (S.smul_mem _ hg)) (S.smul_mem _ hf)
    have hsub := S.sub_mem huv hsum
    rw [he,add_sub_cancel_left] at hsub
    exact hsub
  have hfg : f*g∈S := by
    have h := S.smul_mem (b*d)⁻¹ hw
    rw [smul_smul,inv_mul_cancel₀ (mul_ne_zero hb hd),one_smul] at h
    exact h
  change spanList bs ⊔ Submodule.span K {f*g}≤S
  exact sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ rfl; exact hfg))

/-- Both positive-degree actual operands admit normalized factors with
the published free parameter count and exactly the same enlarged span. -/
theorem normalized_positive_operands {bs:List K[X]} {u v:K[X]}
    (hu:u∈spanList bs) (hv:v∈spanList bs) (hU:0<u.natDegree) (hV:0<v.natDegree) :
    ∃ i≤bs.length,∃ j≤bs.length,∃ xs ys:List K,
      xs.length=i-1 ∧ ys.length=j-1 ∧
      spanList bs ⊔ Submodule.span K {u*v}=spanList (factor bs i xs*factor bs j ys::bs) := by
  obtain ⟨i,hi,a,b,xs,hx,he⟩:=repr_factor hu
  obtain ⟨j,hj,c,d,ys,hy,hf⟩:=repr_factor hv
  have hb:b≠0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    rw [he,natDegree_C] at hU
    exact (Nat.lt_irrefl 0) hU
  have hd:d≠0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at hf
    rw [hf,natDegree_C] at hV
    exact (Nat.lt_irrefl 0) hV
  exact ⟨i,hi,j,hj,xs,ys,hx,hy,normalized_product_span_eq hi hj a b c d xs ys he hf hb hd⟩

#print axioms normalized_product_span_eq
#print axioms normalized_positive_operands
end
end MultiplicationBudget.Normal
