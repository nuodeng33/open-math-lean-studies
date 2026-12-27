import QuarterRankGeometry
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {E:Type} [Field E] [Algebra ℚ E]

/-- The genuinely free columns complementary to an injective pivot list. -/
def pivotSet {r:ℕ} (p:Fin r→Fin 5) : Finset (Fin 5) := Finset.univ.image p
def freeCols {r:ℕ} (p:Fin r→Fin 5):Finset (Fin 5):=Finset.univ\pivotSet p
lemma freeCols_card {r:ℕ} (p:Fin r→Fin 5) (hp:Function.Injective p) : (freeCols p).card=5-r := by
  classical
  rw [freeCols,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,pivotSet,Finset.card_image_of_injective _ hp,Finset.card_univ,Fintype.card_fin]
lemma freeCols_mem {r:ℕ} (p:Fin r→Fin 5) (j:Fin 5) : j∈freeCols p ↔ j∉range p := by
  classical
  simp [freeCols,pivotSet]

theorem kernel_pivot_mem {r:ℕ} (K:IntermediateField ℚ E) (B:Matrix (Fin 3) (Fin 5) E)
    (v:Fin 5→E) (hB:∀ i j,B i j∈K) (hker:B*ᵥv=0)
    (rows:Fin r→Fin 3) (cols:Fin r→Fin 5) (hc:Function.Injective cols)
    (hd:(B.submatrix rows cols).det≠0)
    (hfree:∀ j∈freeCols cols,v j∈K) : ∀ j,v j∈K := by
  classical
  let A:=B.submatrix rows cols
  let u:Fin r→E:=v∘cols
  let w:Fin r→E:=fun i=>-(∑ j∈freeCols cols,B (rows i) j*v j)
  have hw:∀ i,w i∈K:=by intro i;apply K.neg_mem;exact K.sum_mem fun j hj=>K.mul_mem (hB _ _) (hfree _ hj)
  have hAu : A*ᵥu=w := by
    funext i
    have H:=congrFun hker (rows i)
    change ∑ j:Fin 5,B (rows i) j*v j=0 at H
    have Hsplit := Finset.sum_sdiff (Finset.subset_univ (pivotSet cols)) (f:=fun j=>B (rows i) j*v j)
    change (∑ j∈freeCols cols,B (rows i) j*v j)+(∑ j∈pivotSet cols,B (rows i) j*v j)=_ at Hsplit
    rw [H] at Hsplit
    have Hp : (∑ j∈pivotSet cols,B (rows i) j*v j)=∑ j:Fin r,B (rows i) (cols j)*v (cols j) := by
      rw [pivotSet,Finset.sum_image]
      intro a _ b _ hab;exact hc hab
    rw [Hp] at Hsplit
    change (∑ j:Fin r,B (rows i) (cols j)*v (cols j))=-(∑ j∈freeCols cols,B (rows i) j*v j)
    exact eq_neg_of_add_eq_zero_right Hsplit
  have hu:=matrix_solve_mem K A u w (fun i j=>hB _ _) hw hd hAu
  intro j
  by_cases hj:j∈range cols
  · obtain ⟨k,rfl⟩:=hj;exact hu k
  · exact hfree j ((freeCols_mem cols j).2 hj)

/-- At most 5−r freely chosen entries can enlarge the base field. -/
def freeSet {r:ℕ} (p:Fin r→Fin 5) (v:Fin 5→E):Set E:=(v '' (freeCols p:Set (Fin 5)))
omit [Field E] [Algebra ℚ E] in
lemma freeSet_card_le {r:ℕ} (p:Fin r→Fin 5) (hp:Function.Injective p) (v:Fin 5→E) :
    (freeSet p v).encard≤((5-r:ℕ):ℕ∞) := by
  refine (encard_image_le _ _).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard,freeCols_card p hp]

#print axioms kernel_pivot_mem
#print axioms freeSet_card_le
end
end MultiplicationBudget.BReflection.QuarterRank
