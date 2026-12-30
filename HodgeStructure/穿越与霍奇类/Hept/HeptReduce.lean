import HeptCompose

namespace Heptad
open Polynomial
noncomputable section

theorem zero3 {a b c : ℤ} (h : F ∣ triple a b c) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hf : F.natDegree = 3 := by unfold F; compute_degree!
  have hn : (triple a b c).natDegree ≤ 2 := by unfold triple; compute_degree!
  have ht := eq_zero_of_dvd_of_natDegree_lt h (show (triple a b c).natDegree < F.natDegree
    by omega)
  have hx (j : ℕ) := congrArg (fun p : P => p.coeff j) ht
  have t0 := hx 0
  have t1 := hx 1
  have t2 := hx 2
  norm_num [triple,coeff_mul_X_pow',coeff_mul_X] at t0 t1 t2
  subst a
  simp at t1 t2
  subst b
  simp at t2
  exact ⟨rfl,rfl,t2⟩

theorem residue (a b c d e f : ℤ) :
    U*triple a b c+V*triple d e f =
    triple (4*a-11*b-3*c-3*d+7*e-8*f) (3*a+4*b-11*c+8*d-3*e+7*f)
      (11*a+3*b+4*c-7*d+8*e-3*f)+
      F*(C (11*b+3*c-7*e+8*f) + C (11*c-7*f)*X) := by
  unfold U V F triple
  simp only [map_mul,map_add,map_sub,map_ofNat]
  ring

theorem readings {a b c d e f : ℤ} (ht : ok (triple a b c) (triple d e f) 0) :
    4*a-11*b-3*c-3*d+7*e-8*f=0 ∧ 3*a+4*b-11*c+8*d-3*e+7*f=0 ∧
     11*a+3*b+4*c-7*d+8*e-3*f=0 := by
  rw [ok,mul_zero,add_zero,residue] at ht
  exact zero3 ((dvd_add_left (dvd_mul_right _ _)).mp ht)

end
end Heptad
