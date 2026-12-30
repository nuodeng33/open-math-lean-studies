import KSFinalDominance

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


variable (p : Parameters d)

def X : Fin 8 → ℝ :=
  ![p.b*s,p.a,0,0,p.b*t,0,p.b*(s*t),0]

def Y : Fin 8 → ℝ :=
  ![0,0,p.c,p.e*s,0,p.e*t,0,p.e*(s*t)]

theorem coordinates : ∀ i, X p i ∈ field4 ∧ Y p i ∈ field4 := by
  have ha (r : ℚ) : (r:ℝ) ∈ field4 := rat_mem r
  have h (r : ℚ) (u : ℝ) (hu : u∈field4) := field4.mul_mem (ha r) hu
  have hs := field4.mul_mem s_mem t_mem
  intro i
  fin_cases i <;> constructor <;> first | exact field4.zero_mem | exact ha _ | exact h _ _ s_mem | exact h _ _ t_mem | exact h _ _ hs

theorem frame_norm : vDot ℝ d (X p) (X p) = 1 ∧
    vDot ℝ d (Y p) (Y p) = 1 ∧ vDot ℝ d (X p) (Y p) = 0 := by
  have ha : (p.a:ℝ)*p.a-(2*(d:ℝ)+9)*p.b*p.b=1 := by exact_mod_cast p.normA
  have hc : (p.c:ℝ)*p.c-11*p.e*p.e=1 := by exact_mod_cast p.normC
  have hst : (s*t)^2=6 := by rw [mul_pow,s_sq,t_sq];norm_num
  norm_num [vDot,X,Y]
  constructor
  · linear_combination ha - (p.b:ℝ)^2*((d:ℝ)*s_sq + t_sq + hst)
  · linear_combination hc - (p.e:ℝ)^2*(s_sq+t_sq+hst)

abbrev posA (d : ℚ) := eV d 1
abbrev posB (d : ℚ) := eV d 2
abbrev U (d : ℚ) (i : Fin 3) := eV d (negFirst i)
abbrev V (d : ℚ) (i : Fin 3) := eV d (negLast i)
def P (d : ℚ) := posA d * posB d

def firstPart (q : ℚ) (r : ℚ) (x y z w : QMat) : M ℝ :=
  (q:ℝ) • base ℝ x + ((r:ℝ)*s) • base ℝ y + ((r:ℝ)*t) • base ℝ z +
    ((r:ℝ)*(s*t)) • base ℝ w

theorem first_expand : (fibre ℝ).vec (includeV ℝ d (X p)) =
    firstPart p.a p.b (posA d) (U d 0) (U d 1) (U d 2) := by
  rw [expandV]
  simp [Fin.sum_univ_succ,X,firstPart,U,posA,negFirst]
  abel

theorem second_expand : (fibre ℝ).vec (includeV ℝ d (Y p)) =
    firstPart p.c p.e (posB d) (V d 0) (V d 1) (V d 2) := by
  rw [expandV]
  simp [Fin.sum_univ_succ,Y,firstPart,V,posB,negLast]
  abel

end Quartic
end
end KSFinal
