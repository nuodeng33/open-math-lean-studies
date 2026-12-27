import FirstPoleMidOddPivots
import FirstPoleShadowLaws

/-! A single small remainder gives a frame over the residue field.
Keep all eight coefficients available even if the constant of the octic is zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 21000

variable {K : Type} [Field K] {A : ValuationSubring K} {τ : K}
open PairRows

theorem shadow_frame (hn : τ≠0) (hs : A.valuation τ<1)
    {a : K} (ha : A.valuation a<1)
    {R Q G B : K[X]} (hb : Centered B 8) (hg : Centered G 4)
    (hQ : Q.natDegree≤6) (hR : R.natDegree≤11)
    (low : lowSpace ((C a*R+Q*G)%ₘB))
    (b : (parityGrade A.valuation (A.valuation τ)).Good B)
    (g : (parityGrade A.valuation (A.valuation τ)).Good G)
    (r : (parityGrade A.valuation (A.valuation τ)).Good R)
    (q : (parityGrade A.valuation (A.valuation τ)).Good Q)
    : ∃ z : Frame (ResidueField A),
      z.q=shadow A τ Q 0 ∧ z.h=shadow A τ Q 1 ∧ z.g=shadow A τ G 0 ∧
      z.f=shadow A τ G 1 ∧ z.b=shadow A τ B 0 ∧ z.r=shadow A τ B 1 := by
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
  exact ⟨z,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms shadow_frame
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
