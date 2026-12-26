import FirstSliceSmall019

/-! Factor the two successive norms after mapping the coefficient ring
to an algebraically closed field. The two roots at either stage can agree.
The auxiliary probes test a univariate identity of degree at most sixteen.
No restriction is made on the images of the original four parameters. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000

section OneLayer
variable {R F : Type} [CommRing R] [Field F] {a b : R}
local notation "Q" => QuadraticAlgebra R a b

theorem root_value (φ : R →+* F) (ψ : Q →+* F)
    (h : ∀ c, ψ (algebraMap R Q c)=φ c) (z : Q) :
    ψ z=φ z.re+φ z.im*ψ QuadraticAlgebra.omega := by
  rcases z with ⟨x,y⟩
  change ψ (⟨x,y⟩ : Q)=φ x+φ y*ψ _
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul,h,h]

theorem pair_factor [IsAlgClosed F] [NeZero (2:F)] (φ : R →+* F) (a b : R) :
    ∃ ψ ψ' : QuadraticAlgebra R a b →+* F,
      ∀ z, φ (QuadraticAlgebra.norm z)=ψ z*ψ' z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((φ b)^2+4*φ a) zero_lt_two
  let x : F := (φ b+w)/2
  have hx : x*x=φ a+φ b*x := by
    unfold x
    field_simp
    linear_combination hw
  have hx' : (φ b-x)*(φ b-x)=φ a+φ b*(φ b-x) := by linear_combination hx
  obtain ⟨ψ,h,hω⟩ := lift_root φ x hx
  obtain ⟨ψ',h',hω'⟩ := lift_root φ (φ b-x) hx'
  refine ⟨ψ,ψ',?_⟩
  intro z
  rw [root_value φ ψ h,root_value φ ψ' h',hω,hω',QuadraticAlgebra.norm_def]
  simp only [map_sub,map_add,map_mul]
  linear_combination (φ z.im)^2 * hx
end OneLayer

variable {R F : Type} [CommRing R] [Field F] (p : Seed R)

def towerNorm (z : p.Second) : R := QuadraticAlgebra.norm (QuadraticAlgebra.norm z)

theorem four_factors [IsAlgClosed F] [NeZero (2:F)] (φ : R →+* F) :
    ∃ a b c d : p.Second →+* F,
      ∀ z, φ (p.towerNorm z)=(a z*b z)*(c z*d z) := by
  obtain ⟨ψ,ψ',h⟩ := pair_factor φ p.square 0
  obtain ⟨a,b,ha⟩ := pair_factor ψ p.constT p.linT
  obtain ⟨c,d,hc⟩ := pair_factor ψ' p.constT p.linT
  refine ⟨a,b,c,d,?_⟩
  intro z
  rw [towerNorm,h,ha,hc]

def probe (s : Fin 17) : p.Second :=
  ∑ i : Fin 5, p.residual i*(s.val:p.Second)^i.val

def valuePoly (a : p.Second →+* F) : F[X] :=
  ∑ i : Fin 5, Polynomial.C (a (p.residual i))*Polynomial.X^i.val

theorem value_eval (a : p.Second →+* F) (s : Fin 17) :
    (p.valuePoly a).eval (s.val:F)=a (p.probe s) := by
  simp only [valuePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,probe,map_sum,map_mul,map_pow,map_natCast]

theorem value_degree (a : p.Second →+* F) : Slice.Cap (p.valuePoly a) 4 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact ((Slice.Cap.const _).mul ((Slice.Cap.var F).pow i.val)).widen (by omega)

theorem value_coeff (a : p.Second →+* F) (i : Fin 5) :
    (p.valuePoly a).coeff i.val=a (p.residual i) := by
  unfold valuePoly
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have n : j.val≠i.val := fun e => h (Fin.ext e)
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (Ne.symm n)]
  · simp

theorem value_ne (a : p.Second →+* F) (hu : (1:p.Second) ∈ p.smallIdeal) :
    p.valuePoly a≠0 := by
  intro h
  have hc : p.smallIdeal ≤ RingHom.ker a := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,←p.value_coeff a i,h,Polynomial.coeff_zero]
  have h₁ : a 1=0 := hc hu
  exact one_ne_zero ((map_one a).symm.trans h₁)

#print axioms pair_factor
#print axioms four_factors
#print axioms value_eval
#print axioms value_degree
#print axioms value_coeff
#print axioms value_ne
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
