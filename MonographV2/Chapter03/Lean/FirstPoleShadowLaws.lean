import FirstPoleJetTrace
import FirstPoleDirection

/-! The two shadows of a small scalar multiple vanish. Division
by a monic octic then gives two exact equations over the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 21000

variable {K : Type} [Field K] {A : ValuationSubring K} {τ : K}

theorem shadow_times_small (hn : τ≠0) {a : K} (ha : A.valuation a<1)
    {P : K[X]} (p : (parityGrade A.valuation (A.valuation τ)).Good P)
    (j : ℕ) : shadow A τ (C a*P) j=0 := by
  ext i
  rw [shadow_coeff,coeff_zero,view,coeff_C_mul,layer,mul_div_assoc]
  have t : A.valuation (a*(P.coeff (2*i+j)/τ^((2*i+j)%2)))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (rescale_le hn (p _))).trans_lt ha
  exact (reads.of_lt t).2

theorem shadow_low {S : K[X]} (hl : lowSpace S) :
    (shadow A τ S 0).natDegree≤2 ∧ (shadow A τ S 1).natDegree≤0 := by
  refine ⟨shadow_degree (by have := hl.1; omega),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have z : S.coeff (2*j+1)=0 := by
    by_cases e : j=1
    · subst j
      exact hl.2
    exact coeff_eq_zero_above hl.1 (by omega)
  rw [shadow_coeff,view,z,layer_zero]

theorem shadow_reduce (hn : τ≠0) (hs : A.valuation τ<1)
    {a : K} (ha : A.valuation a<1)
    {R Q G B : K[X]} (hb : Centered B 8)
    (b : (parityGrade A.valuation (A.valuation τ)).Good B)
    (g : (parityGrade A.valuation (A.valuation τ)).Good G)
    (r : (parityGrade A.valuation (A.valuation τ)).Good R)
    (q : (parityGrade A.valuation (A.valuation τ)).Good Q) :
    let M := C a*R+Q*G
    let U := M/ₘB
    let S := M%ₘB
    let f := shadow A τ
    f Q 0*f G 0=f S 0+f B 0*f U 0 ∧
    f Q 1*f G 0+f Q 0*f G 1=f S 1+f B 1*f U 0+f B 0*f U 1 := by
  intro M U S f
  let h := parityGrade A.valuation (A.valuation τ)
  have ka : h.pure 0 a := ⟨ha.le,fun j => False.elim (by omega)⟩
  have er : h.Good (C a*R) := h.good_mul (h.constant ka) r
  have eg : h.Good (Q*G) := h.good_mul q g
  have em : h.Good M := h.good_add er eg
  obtain ⟨ku,ks⟩ := h.good_div_mod M B em b hb.monic (by rw [hb.degree])
  have step (i : ℕ) : f (Q*G) i=f S i+f (B*U) i := by
    have eq : C a*R+Q*G=S+B*U := (modByMonic_add_div M B).symm
    have v := congrArg (fun H => shadow A τ H i) eq
    change shadow A τ (C a*R+Q*G) i=shadow A τ (S+B*U) i at v
    rw [shadow_add hn er eg,shadow_times_small hn ha r,zero_add,
      shadow_add hn ks (h.good_mul b ku)] at v
    exact v
  constructor
  · exact (shadow_even_mul hn hs q g).symm.trans ((step 0).trans
      (congrArg (f S 0 + ·) (shadow_even_mul hn hs b ku)))
  rw [add_assoc]
  exact (shadow_odd_mul hn hs q g).symm.trans ((step 1).trans
    (congrArg (f S 1 + ·) (shadow_odd_mul hn hs b ku)))

#print axioms shadow_times_small
#print axioms shadow_low
#print axioms shadow_reduce
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
