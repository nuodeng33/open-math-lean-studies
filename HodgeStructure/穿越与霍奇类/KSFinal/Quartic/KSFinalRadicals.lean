import KSFinalCombined
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.IntermediateField.Basic

namespace KSFinal
noncomputable section
namespace Quartic


def s : ℝ := Real.sqrt 2
def t : ℝ := Real.sqrt 3

theorem s_sq : s^2=2 := Real.sq_sqrt (by norm_num)
theorem t_sq : t^2=3 := Real.sq_sqrt (by norm_num)

theorem nonSquare (n : ℕ) (hn : ¬ IsSquare n) (a : ℚ) : a^2 ≠ n := by
  intro h
  exact hn ((Rat.isSquare_natCast_iff).mp ⟨a,by rw [← pow_two,h]⟩)

theorem independent_s (a b : ℚ) (h : (a:ℝ)+b*s=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · subst b
    simpa using h
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have he : s=((-a/b:ℚ):ℝ) := by
    push_cast
    rw [eq_div_iff hb']
    linarith
  have hh : ((-a/b:ℚ):ℝ)^2=2 := he ▸ s_sq
  exfalso
  exact nonSquare 2 (by decide +kernel) (-a/b) (by exact_mod_cast hh)

theorem independent_t (a b : ℚ) : t ≠ (a:ℝ)+b*s := by
  intro he
  have h : ((a^2+2*b^2-3:ℚ):ℝ)+((2*a*b:ℚ):ℝ)*s=0 := by
    push_cast
    have ht := t_sq
    rw [he] at ht
    linear_combination ht - (b:ℝ)^2 * s_sq
  obtain ⟨h1,h2⟩ := independent_s _ _ h
  rcases mul_eq_zero.mp h2 with h3|hb
  · have ha : a=0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
    apply nonSquare 6 (by decide +kernel) (2*b)
    subst a
    norm_num at h1 ⊢
    linarith
  · apply nonSquare 3 (by decide +kernel) a
    subst b
    norm_num at h1 ⊢
    linarith

theorem independent (a b c d : ℚ)
    (h : (a:ℝ)+b*s+c*t+d*(s*t)=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  by_cases hh : (c:ℝ)+d*s=0
  · obtain ⟨rfl,rfl⟩ := independent_s c d hh
    simp only [Rat.cast_zero,zero_mul,add_zero] at h
    exact ⟨(independent_s a b h).1,(independent_s a b h).2,rfl,rfl⟩
  have hn : c^2 - 2*d^2 ≠ 0 := by
    by_cases hd : d=0
    · subst d
      simp at hh ⊢
      exact_mod_cast hh
    · intro he
      apply nonSquare 2 (by decide +kernel) (c/d)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hd)]
      norm_num
      linarith
  exfalso
  apply independent_t ((2*b*d-a*c)/(c^2-2*d^2)) ((a*d-b*c)/(c^2-2*d^2))
  have hn' : (c:ℝ)^2-2*(d:ℝ)^2 ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  linear_combination ((c:ℝ)-d*s) * h + ((b:ℝ)*d+(d:ℝ)^2*t)*s_sq

end Quartic
end
end KSFinal
