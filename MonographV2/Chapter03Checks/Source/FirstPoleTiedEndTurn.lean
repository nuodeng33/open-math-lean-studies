import FirstPoleTiedQPoly
import FirstPoleTiedRowOps

/-! Rewrite the third pole in reciprocal coordinates, replacing x by its product with c and setting the unit t equal to one. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 12500000

variable {K : Type} [Field K]

def endPoint (w : Fin 11 → K) : Fin 11 → K :=
  ![w 0,w 1,w 2,w 3,w 4,w 5*w 8,1,w 7,(w 8)⁻¹,w 9,w 10]

def endTerm (t : Term) : Term :=
  ⟨t.c,![t.e 0,t.e 1,t.e 2,t.e 3,t.e 4,t.e 5,0,t.e 7,1+t.e 5-t.e 8,t.e 9,t.e 10]⟩

theorem end_term (w : Fin 11 → K) (h : w 6=1) (ne : w 8≠0)
    (t : Term) (le : t.e 8≤1+t.e 5) :
    termEval (endPoint w) (endTerm t)=(w 8)⁻¹*termEval w t := by
  have key : ((w 8)⁻¹)^(1+t.e 5-t.e 8)=((w 8)⁻¹)^(1+t.e 5)*w 8^(t.e 8) := by
    conv_rhs => rw [←Nat.sub_add_cancel le,pow_add,mul_assoc,←mul_pow,inv_mul_cancel₀ ne,
      one_pow,mul_one]
  have cancel : (w 8)^(t.e 5)*((w 8)⁻¹)^(t.e 5)=1 := by
    rw [←mul_pow,mul_inv_cancel₀ ne,one_pow]
  rw [termEval_explicit,termEval_explicit]
  change (t.c:K)*w 0^(t.e 0)*w 1^(t.e 1)*w 2^(t.e 2)*w 3^(t.e 3)*w 4^(t.e 4)*
    (w 5*w 8)^(t.e 5)*(1:K)^0*w 7^(t.e 7)*((w 8)⁻¹)^(1+t.e 5-t.e 8)*
    w 9^(t.e 9)*w 10^(t.e 10)=_
  rw [key,pow_add,pow_one,mul_pow,h,one_pow]
  conv_rhs =>
    rw [←mul_one ((w 8)⁻¹ * _)]
    arg 2
    rw [←cancel]
  ring

def endReady (l : List Term) := l.all fun t => decide (t.e 8≤1+t.e 5)

theorem end_zero (w : Fin 11 → K) (h : w 6=1) (ne : w 8≠0) (l : List Term)
    (le : endReady l=true) (ev : evalTerms l w=0) :
    evalTerms (l.map endTerm) (endPoint w)=0 := by
  have q : evalTerms (l.map endTerm) (endPoint w)=(w 8)⁻¹*evalTerms l w := by
    rw [evalTerms,evalTerms,List.map_map,←List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact end_term w h ne t (of_decide_eq_true (List.all_eq_true.mp le t ht))
  rw [q,ev,mul_zero]

#print axioms end_term
#print axioms end_zero
end
end MultiplicationBudget.BReflection.Balanced.Blowup
