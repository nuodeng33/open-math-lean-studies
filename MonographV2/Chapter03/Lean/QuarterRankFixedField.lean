import QuarterRankModel
import QuarterRankGeometry
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Polynomial
noncomputable section
set_option maxHeartbeats 2000000
variable {E:Type} [Field E] [Algebra ℚ E]

lemma fixedOut_map {R S:Type} [CommRing R] [CommRing S] (f:R→+*S) (x:Source R) :
    fixedOut (f∘x)=f∘fixedOut x := by
  have ha : (out (f∘x)).a=((out x).a).map f := by
    simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
      scalar,oct,twelve,low,upoly,vpoly,rpoly,Function.comp_apply,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  have hb : (out (f∘x)).b=((out x).b).map f := by
    simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
      scalar,oct,twelve,low,upoly,vpoly,rpoly,Function.comp_apply,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      Polynomial.map_zero]
  funext i
  simp only [fixedOut,ha,hb,Polynomial.coeff_map,Function.comp_apply]
  split <;> rfl

lemma fixedOut_mem (K:IntermediateField ℚ E) (z:Source E)
    (h:∀ i:Fin 31,i.val<21→z i∈K) : ∀ i,fixedOut z i∈K := by
  let zK:Source K:=fun i=>if hi:i.val<21 then ⟨z i,h i hi⟩ else 0
  have hcon:fixedOut z=fixedOut ((K.val:K→+*E)∘zK) := by
    apply fixedOut_congr
    intro i hi
    simp [zK,hi]
  rw [hcon,fixedOut_map]
  intro i
  exact (fixedOut zK i).property

lemma fifteen_impossible (z:Source E) (hz:AlgebraicIndependent ℚ (fixedOut z))
    (S:Set E) (hS:trRank S≤15)
    (h:∀ i:Fin 31,i.val<21→z i∈IntermediateField.adjoin ℚ S) : False := by
  have H:=readout_rank hz (fixedOut_mem _ z h)
  norm_num at H hS
  exact (by decide : ¬(16:ℕ∞)≤15) (H.trans hS)

lemma small_range_impossible (z:Source E) (hz:AlgebraicIndependent ℚ (fixedOut z))
    (p:Fin 15→E) (h:∀ i:Fin 31,i.val<21→z i∈IntermediateField.adjoin ℚ (range p)) : False :=
  fifteen_impossible z hz _ (rank_range_le p) h

lemma known {n:ℕ} (p:Fin n→E) (j:Fin n) : p j∈IntermediateField.adjoin ℚ (range p) :=
  IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩

#print axioms fixedOut_mem
#print axioms fifteen_impossible
end
end MultiplicationBudget.BReflection.QuarterRank
