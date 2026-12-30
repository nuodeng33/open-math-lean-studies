import KSFinalQuarticExpand

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem join_zero (a b c e : QMat) (h : join a b c e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ e=0 := by
  have hh (i j) : a i j=0 ∧ b i j=0 ∧ c i j=0 ∧ e i j=0 := by
    apply independent
    have ht := congrArg (fun X : M ℝ => X i j) h
    simp only [join,Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul,
      change_apply,show ∀ x : ℚ, Rat.castHom ℝ x = (x:ℝ) from fun _ => rfl] at ht
    linear_combination ht
  exact ⟨Matrix.ext fun i j => (hh _ _).1, Matrix.ext fun i j => (hh _ _).2.1,
    Matrix.ext fun i j => (hh _ _).2.2.1, Matrix.ext fun i j => (hh _ _).2.2.2⟩

theorem join_commutes (a b c e z : QMat)
    (h : join a b c e * base ℝ z = base ℝ z * join a b c e) :
    a*z=z*a ∧ b*z=z*b ∧ c*z=z*c ∧ e*z=z*e := by
  have ht : join (a*z-z*a) (b*z-z*b) (c*z-z*c) (e*z-z*e) = 0 := by
    simp only [join,add_mul,mul_add,smul_mul_assoc,mul_smul_comm] at h
    simp only [join,map_sub,map_mul,smul_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    abel
  simpa only [sub_eq_zero] using join_zero _ _ _ _ ht

variable (p : Parameters d)

theorem parts (z : QMat) (h : intertwines ℝ d (X p) (Y p) z) :
    constantPart p*z=z*constantPart p ∧ C1 p*z=z*C1 p ∧ C2 p*z=z*C2 p ∧ C3 p*z=z*C3 p := by
  rw [intertwines,frame_expand] at h
  exact join_commutes _ _ _ _ _ h

theorem bracket_fixed (i j : Fin 3) :
    P d*(U d i*V d j) = U d i*V d j*P d := by
  obtain ⟨h1,_,h3,_,_⟩ := sample_orthogonal i
  obtain ⟨_,h2,_,h4,_⟩ := sample_orthogonal j
  exact TwoPairs.disjoint _ _ _ _ (eV_anti d _ _ h1) (eV_anti d _ _ h2)
    (eV_anti d _ _ h3) (eV_anti d _ _ h4)

theorem constant_fixed : P d * smallPart p = smallPart p * P d := by
  simp only [smallPart,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,bracket_fixed]

theorem P_sq (d : ℚ) : P d * P d = -1 := by
  obtain ⟨ha,hb,_,_⟩ := sample_weights d 0
  have hx : eV d 1 * eV d 1 = 1 := by rw [eV_square,ha,one_smul]
  rw [P,posA,posB,TwoPairs.common_left _ _ _ hx (eV_anti d 1 2 (by decide)),
    eV_square,hb,one_smul]

end Quartic
end
end KSFinal
