import FirstPoleFreeJet
import FirstPoleEvenLabels

/-! After two leading equations, any two further zero entries among the three designated triangular coordinates would leave only fifteen even parameters. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E] [CharZero E]
namespace SplitJet
variable (z : SplitJet E)

def D₀ := z.V.coeff 1-z.V.coeff 2*z.W.coeff 1+z.W.coeff 1^3
def L₀ := z.L.coeff 1-z.L.coeff 2*z.W.coeff 1
def U₀ := z.P.coeff 3-2*z.W.coeff 1*z.P.coeff 4

def collapse : Prop :=
  (z.D₀=0 ∧ z.L₀=0) ∨ (z.D₀=0 ∧ z.U₀=0) ∨ (z.L₀=0 ∧ z.U₀=0)

theorem parameter (e : z.collapse) :
    ∃ a : E, ∀ D : IntermediateField ℚ E, a∈D → z.D₀∈D ∧ z.L₀∈D ∧ z.U₀∈D := by
  rcases e with ⟨d,l⟩|⟨d,u⟩|⟨l,u⟩
  · exact ⟨z.U₀,fun D h => ⟨d.symm ▸ D.zero_mem,l.symm ▸ D.zero_mem,h⟩⟩
  · exact ⟨z.L₀,fun D h => ⟨d.symm ▸ D.zero_mem,h,u.symm ▸ D.zero_mem⟩⟩
  exact ⟨z.D₀,fun D h => ⟨h,l.symm ▸ D.zero_mem,u.symm ▸ D.zero_mem⟩⟩

theorem triangular_count (k : z.V.coeff 3=2*z.W.coeff 1) (f : z.L.coeff 3=0)
    (e : z.collapse) :
    ∃ u : Fin 15 → E, written (IntermediateField.adjoin ℚ (Set.range u))
      (z.R+z.T*z.P+z.T*z.T*z.V) := by
  obtain ⟨a,select⟩ := z.parameter e
  let u : Fin 15 → E := ![z.V.coeff 0,z.V.coeff 2,z.W.coeff 0,z.W.coeff 1,
    z.P.coeff 0,z.P.coeff 1,z.P.coeff 2,z.P.coeff 4,
    z.R.coeff 0,z.R.coeff 1,z.R.coeff 2,z.R.coeff 3,z.R.coeff 4,z.R.coeff 5,a]
  let D := IntermediateField.adjoin ℚ (Set.range u)
  have all (i : Fin 15) : u i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have C0 : z.V.coeff 0∈D := all 0
  have C2 : z.V.coeff 2∈D := all 1
  have wm : z.W.coeff 0∈D := all 2
  have wk : z.W.coeff 1∈D := all 3
  obtain ⟨d,l0,u0⟩ := select D (all 14)
  have two : (2:E)∈D := by rw [show (2:E)=1+1 by ring];exact D.add_mem D.one_mem D.one_mem
  have av : z.V.coeff 3∈D := by rw [k];exact D.mul_mem two wk
  have vd : z.V.coeff 1∈D := by
    rw [show z.V.coeff 1=z.D₀+z.V.coeff 2*z.W.coeff 1-z.W.coeff 1^3 by unfold D₀;ring]
    rw [show z.W.coeff 1^3=z.W.coeff 1*z.W.coeff 1*z.W.coeff 1 by ring]
    exact D.sub_mem (D.add_mem d (D.mul_mem C2 wk)) (D.mul_mem (D.mul_mem wk wk) wk)
  have v : written D z.V := by
    apply written.leading z.mv z.dv
    intro i hi
    interval_cases i
    · exact C0
    · exact vd
    · exact C2
    · exact av
  have w : written D z.W := by
    apply written.leading z.mw z.dw
    intro i hi
    interval_cases i
    · exact wm
    · exact wk
  have back (i : ℕ) (r : z.T.coeff i=0) : z.L.coeff i∈D := by
    rw [z.tot,coeff_add] at r
    rw [eq_neg_of_add_eq_zero_left r]
    exact D.neg_mem (v.mul w i)
  have l : written D z.L := by
    apply written.capped z.dl
    intro i hi
    interval_cases i
    · exact back _ z.nt0
    · rw [show z.L.coeff 1=z.L₀+z.L.coeff 2*z.W.coeff 1 by unfold L₀;ring]
      exact D.add_mem l0 (D.mul_mem (back _ z.nt2) wk)
    · exact back _ z.nt2
    rw [f];exact D.zero_mem
  have t : written D z.T := by rw [z.tot];exact l.add (v.mul w)
  have p : written D z.P := by
    apply written.capped z.smallP
    intro i hi
    interval_cases i
    · exact all 4
    · exact all 5
    · exact all 6
    · rw [show z.P.coeff 3=z.U₀+2*z.W.coeff 1*z.P.coeff 4 by unfold U₀;ring]
      exact D.add_mem u0 (D.mul_mem (D.mul_mem two wk) (all 7))
    · exact all 7
  have r : written D z.R := by
    apply written.capped z.dr
    intro i hi
    interval_cases i
    · exact all 8
    · exact all 9
    · exact all 10
    · exact all 11
    · exact all 12
    · exact all 13
  exact ⟨u,(r.add (t.mul p)).add ((t.mul t).mul v)⟩

theorem nonzero_pair (k : z.V.coeff 3=2*z.W.coeff 1)
    (b : z.d.coeff 2≠0) (f : z.L.coeff 3=0)
    (j : z.h.coeff 1=z.W.coeff 1*z.h.coeff 2) (ok : ¬z.collapse) :
    z.D₀=0 ∧ z.L₀≠0 ∧ z.U₀≠0 := by
  have d := z.axis_intercept b f j
  unfold Front.G₀ Front.intercept at d
  rw [k] at d
  have e : z.D₀=0 := by unfold D₀;linear_combination -d
  exact ⟨e,fun l => ok (Or.inl ⟨e,l⟩),fun u => ok (Or.inr (Or.inl ⟨e,u⟩))⟩

#print axioms triangular_count
#print axioms nonzero_pair
end SplitJet
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
