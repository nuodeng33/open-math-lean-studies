import SecondPoleLinkBackward

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {R : Type} [CommRing R] [Nontrivial R]

theorem backward_last {Y T : R[X]} (ht : Centered T 12) :
    let V := vOf Y T
    let P := pOf Y T
    let B := T*T*V
    let a := T.coeff 10
    let b := T.coeff 9
    let A := V.coeff 6+a
    let D := V.coeff 5+b
    Y.coeff 20=B.coeff 20+b*P.coeff 11+a*P.coeff 10+P.coeff 8 ∧
    Y.coeff 18=B.coeff 18+T.coeff 7*P.coeff 11+T.coeff 8*P.coeff 10+
      b*P.coeff 9+cut V P 6+A*P.coeff 8 ∧
    Y.coeff 17=B.coeff 17+T.coeff 6*P.coeff 11+T.coeff 7*P.coeff 10+
      T.coeff 8*P.coeff 9+a*P.coeff 7+cut V P 5+D*P.coeff 8 := by
  let V := vOf Y T
  let P := pOf Y T
  let B := T*T*V
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have hr : (Y%ₘT).natDegree<12 := rem_bound ht.monic ht.degree (by decide)
  have hs (k : ℕ) (hk : 12<k) : Y.coeff k=B.coeff k+(T*P).coeff k := by
    have hh : Y%ₘT+T*P+B=Y := v_decompose Y T
    conv_lhs => rw [←hh]
    rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (hr.trans hk),zero_add,add_comm]
  dsimp only
  unfold cut
  refine ⟨?_,?_,?_⟩
  · have hh := hs 20 (by decide)
    rw [coeff_window ht.degree.le hp 20 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide)] at hh
    linear_combination hh
  · have hh := hs 18 (by decide)
    rw [coeff_window ht.degree.le hp 18 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide)] at hh
    linear_combination hh
  · have hh := hs 17 (by decide)
    rw [coeff_window ht.degree.le hp 17 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide)] at hh
    linear_combination hh

#print axioms backward_last

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
