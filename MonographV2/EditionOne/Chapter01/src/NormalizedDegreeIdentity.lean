module
public import NormalizedSpanEquality
public import MatrixCertificates.MultiplicationUpperDegrees
@[expose] public section
namespace MultiplicationBudget.Normal
open Polynomial
noncomputable section
variable {K:Type*} [Field K]

/-- A positive-degree operand cannot change its pivot degree on removing
its constant and pulling out a nonzero scalar. -/
lemma normalized_factor_degree {bs:List K[X]} {u:K[X]}
    {i:ℕ} {a b:K} {xs:List K}
    (hu:u=C a+b • factor bs i xs) (hU:0<u.natDegree) (hb:b≠0) :
    u.natDegree=(factor bs i xs).natDegree := by
  have he : (b • factor bs i xs).natDegree=(factor bs i xs).natDegree := by
    rw [smul_eq_C_mul,natDegree_C_mul hb]
  have hp:0<(factor bs i xs).natDegree := by
    by_contra h
    have hd := natDegree_add_le (p:=C a) (q:=b • factor bs i xs)
    rw [←hu,natDegree_C,he,show (factor bs i xs).natDegree=0 from Nat.eq_zero_of_not_pos h,max_self] at hd
    omega
  rw [hu,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,he]; exact hp),he]

/-- Published Lemma 1.14 with its actual pivot slots and both original operand
degrees, as well as exact enlarged-space equality and the new parameter bound. -/
theorem normalized_echelon_gate_exact {bs:List K[X]} {ds:List ℕ}
    (hB:Compatible bs ds) {u v:K[X]}
    (hu:u∈spanList bs) (hv:v∈spanList bs) (hU:0<u.natDegree) (hV:0<v.natDegree) :
    ∃ i≤bs.length,∃ j≤bs.length,∃ xs ys:List K,
      u.natDegree=ds[i]?.getD 0 ∧ v.natDegree=ds[j]?.getD 0 ∧
      xs.length=i-1 ∧ ys.length=j-1 ∧
      (factor bs i xs).Monic ∧ (factor bs j ys).Monic ∧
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
  have huD := normalized_factor_degree he hU hb
  have hvD := normalized_factor_degree hf hV hd
  obtain ⟨hm,hmD⟩:=hB.factor_spec hi xs
  obtain ⟨hn,hnD⟩:=hB.factor_spec hj ys
  exact ⟨i,hi,j,hj,xs,ys,huD.trans hmD,hvD.trans hnD,hx,hy,hm,hn,
    normalized_product_span_eq hi hj a b c d xs ys he hf hb hd⟩

#print axioms normalized_echelon_gate_exact
end
end MultiplicationBudget.Normal
