import Mathlib.Tactic

namespace MF25.TiltedZeroBinary

/-- Both constraints come from the true rows after eliminating the same six normal variables. -/
theorem second_stage {K : Type*} [Field K] (hp : (2:K)=0)
    (a b d s : K) (unit : b+1 ≠ 0)
    (first : (s+1)^2*(a^2+b+d^2+1)^2=0)
    (second : (s+1)*((s+1)*(a^2+d^2)+b^2+b*s+b+s)^2=0) :
    s+1=0 := by
  by_contra ns
  have z := (mul_eq_zero.mp first).resolve_left (pow_ne_zero _ ns)
  have za := pow_eq_zero z
  have z' := (mul_eq_zero.mp second).resolve_left ns
  have zb := pow_eq_zero z'
  apply (pow_ne_zero 2 unit)
  linear_combination zb - (s+1)*za + (b+1)*hp

/-- The last fixed-translation residues contradict one another even
before choosing a root of the proposed cubic. -/
theorem fixed_residue {K : Type*} [Field K] (hp : (2:K)=0) (p t j : K)
    (h₇ : p^3+p^2+1=0) (h₈ : p^3+p^2+t=0)
    (h₉ : p^3+p^2*t+p*t+p+j*t+j+t+1=0) : False := by
  have ht : t=1 := by linear_combination h₈-h₇
  rw [ht] at h₉
  have ho : (1:K)=0 := by linear_combination h₇-h₉+(p+j+1)*hp
  exact one_ne_zero ho

/-- The squarefree cubic-slot chart has only the translation direction if
the normalized odd target vanishes. -/
theorem zero_target_translation {K : Type*} [Field K] (a b s p : K)
    (hb : b ≠ 0) (h₁ : p*b*s=0) (h₂ : p*(a^2*s+b^2)=0) : p=0 := by
  by_contra h
  have hs : s=0 := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero h hb)
  simp [hs,h,hb] at h₂

/-- Equal pair sums in a six-element zero-sum set force the remaining
two elements to agree in residue characteristic two. -/
theorem six_root_differences {K : Type*} [Field K] (h₂ : (2:K)=0)
    (a b c d e f : K) (ht : a+b+c+d+e+f=0) (he : a+b=c+d) :
    e=f := by
  linear_combination ht-he-(c+d+f)*h₂

#print axioms zero_target_translation
#print axioms six_root_differences
#print axioms fixed_residue
#print axioms second_stage
end MF25.TiltedZeroBinary
