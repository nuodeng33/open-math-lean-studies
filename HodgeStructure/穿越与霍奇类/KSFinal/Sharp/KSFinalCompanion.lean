import KSFinalSharp

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family

/-- The same operator must have a prescribed adjoint sign and a prescribed
    commutation sign with every axis. A separate symmetry detects it by sign. -/
structure Companion (F : Family K I A) (J : Adjoint K A) (flip neg : Bool) where
  x : A
  unit : IsUnit x
  axis : ∀ i, F.τ i x = if flip then -x else x
  dual : J.ρ x = if neg then -x else x
  symmetry : A
  invertible : IsUnit symmetry
  commutes : ∀ i, F.E i * symmetry = symmetry * F.E i
  reversed : symmetry * x = -(x * symmetry)

variable (F : Family K I A) (J : Adjoint K A)
    {flip neg : Bool}

theorem commute_letters (z : A) (hz : ∀ i, F.E i * z = z * F.E i) (l : List I) :
    (F.letters l).val * z = z * (F.letters l).val := by
  induction l with
  | nil => simp [letters_nil]
  | cons a l ih => rw [letters_cons,mul_assoc,ih,← mul_assoc,hz,mul_assoc]

theorem axis_move (c : Companion F J flip neg) (i : I) :
    F.E i * c.x = c.x * (if flip then -F.E i else F.E i) := by
  rw [← F.shift,c.axis]
  split <;> simp

theorem common_word (x : Companion F J flip false) (y : Companion F J flip true)
    (l : List I) :
    ∃ z, (F.letters l).val * x.x = x.x * z ∧ (F.letters l).val * y.x = y.x * z := by
  induction l with
  | nil => exact ⟨1,by simp [letters_nil],by simp [letters_nil]⟩
  | cons a l ih =>
    obtain ⟨z,hx,hy⟩ := ih
    refine ⟨(if flip then -F.E a else F.E a)*z,?_,?_⟩
    · rw [letters_cons,mul_assoc,hx,← mul_assoc,F.axis_move J x,mul_assoc]
    · rw [letters_cons,mul_assoc,hy,← mul_assoc,F.axis_move J y,mul_assoc]

variable [Invertible (2:K)]

theorem mask_visible [Nontrivial A] (x : Companion F J flip false)
    (y : Companion F J flip true) (s : Finset I) :
    J.mask ((F.word s).val*x.x) ≠ 0 ∨ J.mask ((F.word s).val*y.x) ≠ 0 := by
  obtain ⟨z,hx,hy⟩ := F.common_word J x y s.toList
  have hbad (a : A) (ha : J.mask a = 0) : a + J.ρ a = 0 := by
    rw [Adjoint.mask_val] at ha
    exact (smul_eq_zero.mp ha).resolve_left
      (show ⅟(2:K) ≠ 0 by rw [invOf_eq_inv];exact inv_ne_zero (Invertible.ne_zero _))
  by_contra! h
  have hp := hbad _ h.1
  have hm := hbad _ h.2
  rw [word,J.reverse,x.dual,hx] at hp
  rw [word,J.reverse,y.dual,hy] at hm
  simp only [Bool.false_eq_true,↓reduceIte,← mul_add] at hp
  simp only [↓reduceIte,neg_mul,← mul_neg,← mul_add] at hm
  have hp' := x.unit.mul_left_cancel (hp.trans (mul_zero _).symm)
  have hm' := y.unit.mul_left_cancel (hm.trans (mul_zero _).symm)
  have hz : (2:K) • z = 0 := by
    rw [two_smul]
    calc
      _ = (z + J.ρ (F.letters s.toList).val) + (z + -J.ρ (F.letters s.toList).val) := by abel
      _ = 0 := by rw [hp',hm',zero_add]
  rw [(smul_eq_zero.mp hz).resolve_left (Invertible.ne_zero _),mul_zero] at hx
  exact ((F.letters s.toList).isUnit.mul x.unit).ne_zero hx

end Family
end
end KSFinal
