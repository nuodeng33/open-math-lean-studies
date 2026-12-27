import FirstPoleMidOddPivots
import FirstPoleShadowLaws

/-! The bounds on the two quotient polynomials follow from the
original degree bounds. All eight scalar relations come from this
single division over the valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 21000

variable {K : Type} [Field K] {A : ValuationSubring K} {τ : K}
open PairRows

theorem shadow_slots [CharZero (ResidueField A)] {D : IntermediateField ℚ (ResidueField A)}
    (hn : τ≠0) (hs : A.valuation τ<1)
    {a : K} (ha : A.valuation a<1)
    {R Q G B : K[X]} (hb : Centered B 8) (hg : Centered G 4)
    (hQ : Q.natDegree≤6) (hR : R.natDegree≤11)
    (low : lowSpace ((C a*R+Q*G)%ₘB))
    (b : (parityGrade A.valuation (A.valuation τ)).Good B)
    (g : (parityGrade A.valuation (A.valuation τ)).Good G)
    (r : (parityGrade A.valuation (A.valuation τ)).Good R)
    (q : (parityGrade A.valuation (A.valuation τ)).Good Q)
    (q4 : view A τ Q 4∈D) (q6 : view A τ Q 6∈D) (q5 : view A τ Q 5∈D)
    (g0 : written D (shadow A τ G 0)) (g1 : written D (shadow A τ G 1))
    (b4 : view A τ B 4∈D) (b6 : view A τ B 6∈D)
    (b1 : written D (shadow A τ B 1)) :
    view A τ Q 3∈D ∧ view A τ Q 2∈D ∧ view A τ Q 1∈D ∧
    (view A τ Q 5≠0 → view A τ B 2∈D) := by
  let M := C a*R+Q*G
  let U := M/ₘB
  let S := M%ₘB
  let f := shadow A τ
  have hM : M.natDegree≤11 := bound_add_same ((natDegree_C_mul_le ..).trans hR)
    (natDegree_mul_le.trans (by rw [hg.degree];omega))
  have hu : U.natDegree≤3 := by
    unfold U
    rw [natDegree_divByMonic _ hb.monic,hb.degree]
    omega
  obtain ⟨ev,od⟩ := shadow_reduce hn hs ha hb b g r q
  obtain ⟨mb,db,ob⟩ := shadow_center (A:=A) (ω:=τ) (n:=4) hb (by decide)
  obtain ⟨mg,dg,og⟩ := shadow_center (A:=A) (ω:=τ) (n:=2) hg (by decide)
  obtain ⟨ds,dt⟩ := shadow_low (A:=A) (τ:=τ) low
  have topB : (f B 0).coeff 4=1 := db ▸ mb.coeff_natDegree
  have topG : (f G 0).coeff 2=1 := dg ▸ mg.coeff_natDegree
  let z : Frame (ResidueField A) :=
    ⟨f Q 0,f Q 1,f G 0,f G 1,f B 0,f B 1,f U 0,f U 1,f S 0,f S 1,
      topG,topB,shadow_degree (by omega),shadow_degree (by omega),dg.le,og,db.le,ob,
      shadow_degree (by omega),shadow_degree (by omega),ds,dt,ev,od⟩
  have t : (f Q 1).coeff 1∈D ∧ (f Q 0).coeff 1∈D ∧ (f Q 1).coeff 0∈D ∧
      ((f Q 1).coeff 2≠0 → (f B 0).coeff 1∈D) := by
    refine z.read_slots (D:=D) ?_ ?_ ?_ g0 g1 ?_ ?_ b1
    all_goals dsimp only [z,f];rw [shadow_coeff]
    · exact q4
    · exact q6
    · exact q5
    · exact b4
    · exact b6
  dsimp only [f] at t
  simp only [shadow_coeff] at t
  exact t

#print axioms shadow_slots
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
