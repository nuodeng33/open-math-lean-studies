import FirstPoleTiedWBase
import FirstPoleTiedLayer

/-! On the last chart use the reciprocal of the unbounded coordinate in each quotient equation. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

def inversePoint {K : Type} [Field K] (w : Fin 11 → K) : Fin 11 → K :=
  ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,(w 7)⁻¹,w 8,w 9,w 10]

def turn (j : Fin 11) (t : Term) : Term :=
  ⟨t.c,![t.e 0,t.e 1,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,uDeg j-t.e 7,t.e 8,t.e 9,t.e 10]⟩

def sideSystem (j : Fin 11) := (sideRow j).map (turn j)

variable {K : Type} [Field K]

theorem reversed (w : Fin 11 → K) (n : w 7≠0)
    (j : Fin 11) (t : Term) (h : t.e 7≤uDeg j) :
    termEval (inversePoint w) (turn j t) = ((w 7)⁻¹)^(uDeg j)*termEval w t := by
  have key : ((w 7)⁻¹)^(uDeg j-t.e 7)=((w 7)⁻¹)^(uDeg j)*w 7^(t.e 7) := by
    conv_rhs => rw [←Nat.sub_add_cancel h,pow_add,mul_assoc,←mul_pow,inv_mul_cancel₀ n,one_pow,mul_one]
  rw [termEval_explicit,termEval_explicit]
  change (t.c:K)*w 0^(t.e 0)*w 1^(t.e 1)*w 2^(t.e 2)*w 3^(t.e 3)*w 4^(t.e 4)*w 5^(t.e 5)*w 6^(t.e 6)*((w 7)⁻¹)^(uDeg j-t.e 7)*w 8^(t.e 8)*w 9^(t.e 9)*w 10^(t.e 10)=_
  rw [key]
  ring

theorem side_system_zero {H S : K} {w : Fin 11 → K}
    (p : w 9=1) (q : w 1=1) (hu : w 7≠0) (h : ∀ j,liftRow H S w j=0)
    (j : Fin 11) :
    evalTerms (sideSystem j) (inversePoint (sidePoint H S w))=0 := by
  let v := sidePoint H S w
  have e : evalTerms (sideRow j) v=0 := side_zero p q h j
  have key : evalTerms (sideSystem j) (inversePoint v)=((v 7)⁻¹)^(uDeg j)*evalTerms (sideRow j) v := by
    rw [evalTerms,evalTerms,sideSystem,List.map_map,←List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact reversed v hu j _ (terms_valid j a ha).2.2.2.1
  rw [key,e,mul_zero]

#print axioms reversed
#print axioms side_system_zero
end
end MultiplicationBudget.BReflection.Balanced.Blowup
