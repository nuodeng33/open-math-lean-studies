import FirstPoleEvenLabels

/-! Parameter count when only the constant of the even quotient
remainder is present. The top coefficients of V and T are one. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

variable {E : Type} [Field E] [CharZero E]

theorem even_fifteen {T V P R : E[X]} (ht : T.Monic) (nt : T.natDegree=6)
    (hv : V.Monic) (nv : V.natDegree=4) (np : P.natDegree=0)
    (hr : ∀ j, 2 < j → R.coeff j=R.coeff 4*V.coeff j) :
    ∃ z : Fin 15 → E, written (IntermediateField.adjoin ℚ (Set.range z)) (R+T*P+T*T*V) := by
  let z : Fin 15 → E :=
    ![T.coeff 0,T.coeff 1,T.coeff 2,T.coeff 3,T.coeff 4,T.coeff 5,
      V.coeff 0,V.coeff 1,V.coeff 2,V.coeff 3,P.coeff 0,
      R.coeff 0,R.coeff 1,R.coeff 2,R.coeff 4]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 15) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have a : written D T := by
    apply written.leading ht nt
    intro i hi
    interval_cases i
    · exact all 0
    · exact all 1
    · exact all 2
    · exact all 3
    · exact all 4
    · exact all 5
  have b : written D V := by
    apply written.leading hv nv
    intro i hi
    interval_cases i
    · exact all 6
    · exact all 7
    · exact all 8
    · exact all 9
  have c : written D P := by
    rw [eq_C_of_natDegree_eq_zero np]
    exact written.const (all 10)
  have d : written D R := by
    refine written.quadratics (a:=R.coeff 4) (all 14) b hr ?_
    intro i hi
    interval_cases i
    · exact all 11
    · exact all 12
    · exact all 13
  exact ⟨z,(d.add (a.mul c)).add ((a.mul a).mul b)⟩

#print axioms even_fifteen
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
