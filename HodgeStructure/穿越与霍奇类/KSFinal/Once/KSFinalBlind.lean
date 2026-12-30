import KSFinalShared

namespace KSFinal
noncomputable section

namespace Background

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (t e : A)

/-- The subalgebra of transformations unable to distinguish the two
    tests x and tx when x commutes with t and anticommutes with e. -/
def blind : Subalgebra K (Module.End K A) where
  carrier := {P | ∀ x, t*x = x*t → e*x = -(x*e) →
    t*P x = P x*t ∧ e*P x = -(P x*e) ∧ P (t*x) = t*P x}
  add_mem' := by
    intro P Q hp hq x ht he
    obtain ⟨h1,h2,h3⟩ := hp x ht he
    obtain ⟨h4,h5,h6⟩ := hq x ht he
    simp only [LinearMap.add_apply,add_mul,mul_add,h1,h2,h3,h4,h5,h6,neg_add,true_and]
  mul_mem' := by
    intro P Q hp hq x ht he
    obtain ⟨h1,h2,h3⟩ := hq x ht he
    obtain ⟨h4,h5,h6⟩ := hp (Q x) h1 h2
    exact ⟨h4,h5,(congrArg P h3).trans h6⟩
  one_mem' := by
    intro x ht he
    exact ⟨ht,he,rfl⟩
  zero_mem' := by
    intro x _ _
    simp
  algebraMap_mem' := by
    intro c x ht he
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply,one_apply_eq_self,mul_smul_comm,smul_mul_assoc,
      ht,he,smul_neg,true_and]

theorem left_mem (z : A) (htz : t*z=z*t) (hez : e*z=z*e) :
    LinearMap.mulLeft K z ∈ blind K t e := by
  intro x ht he
  change t*(z*x) = z*x*t ∧ e*(z*x) = -(z*x*e) ∧ z*(t*x) = t*(z*x)
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc,htz,mul_assoc,ht,mul_assoc]
  · rw [← mul_assoc,hez,mul_assoc,he,mul_neg,mul_assoc]
  · rw [← mul_assoc,← htz,mul_assoc]

theorem right_mem (z : A) (htz : t*z=z*t) (hez : e*z=z*e) :
    LinearMap.mulRight K z ∈ blind K t e := by
  intro x ht he
  change t*(x*z) = x*z*t ∧ e*(x*z) = -(x*z*e) ∧ t*x*z = t*(x*z)
  refine ⟨?_,?_,mul_assoc _ _ _⟩
  · rw [← mul_assoc,ht,mul_assoc,htz,mul_assoc]
  · rw [← mul_assoc,he,neg_mul,mul_assoc,hez,mul_assoc]

theorem adj_mem (J : Adjoint K A) (ht : J.ρ t=t) (he : J.ρ e=e) :
    J.ρ ∈ blind K t e := by
  intro x ht' he'
  have ha := congrArg J.ρ ht'
  have hb := congrArg J.ρ he'
  rw [J.reverse,J.reverse,ht] at ha
  rw [J.reverse,map_neg,J.reverse,he] at hb
  refine ⟨ha.symm,?_,?_⟩
  · rw [hb,neg_neg]
  · rw [J.reverse,ht,ha]

end Background

end
end KSFinal
