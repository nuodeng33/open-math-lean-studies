import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace QuarticContact

variable {K : Type*} [Field K]

def pf (a b c e f h : K) := a*h - b*f + c*e

theorem four {a b c e f h r s t u : K} (p : pf a b c e f h ≠ 0)
    (x : a*s + b*t + c*u = 0)
    (y : -a*r + e*t + f*u = 0)
    (z : -b*r - e*s + h*u = 0)
    (w : -c*r - f*s - h*t = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  have reduce : ∀ x : K, pf a b c e f h * x = 0 → x = 0 := fun _ eq => (mul_eq_zero.mp eq).resolve_left p
  refine ⟨?_,?_,?_,?_⟩ <;> apply reduce <;> unfold pf
  · linear_combination -h*y + f*z - e*w
  · linear_combination h*x - c*z + b*w
  · linear_combination -f*x + c*y - a*w
  · linear_combination e*x - b*y + a*z

def radical (a b c d e f g h i j : K) (x : Fin 5 → K) : Prop :=
  a*x 1 + b*x 2 + c*x 3 + d*x 4 = 0 ∧
  -a*x 0 + e*x 2 + f*x 3 + g*x 4 = 0 ∧
  -b*x 0 - e*x 1 + h*x 3 + i*x 4 = 0 ∧
  -c*x 0 - f*x 1 - h*x 2 + j*x 4 = 0 ∧
  -d*x 0 - g*x 1 - i*x 2 - j*x 3 = 0

theorem change {a b c d e f g h i j : K} {x y : Fin 5 → K}
    (hx : radical a b c d e f g h i j x)
    (hy : radical a b c d e f g h i j y) :
    radical a b c d e f g h i j (x-y) := by
  obtain ⟨r,s,t,u,v⟩ := hx
  obtain ⟨r',s',t',u',v'⟩ := hy
  simp only [radical,Pi.sub_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination r-r'
  · linear_combination s-s'
  · linear_combination t-t'
  · linear_combination u-u'
  · linear_combination v-v'

theorem small {a b c d e f g h i j : K}
    (hp : pf a b c e f h ≠ 0 ∨ pf a b d e g i ≠ 0 ∨ pf a c d f g j ≠ 0) :
    ∃ k : Fin 5, ∀ x : Fin 5 → K,
      radical a b c d e f g h i j x → x k = 0 → x = 0 := by
  rcases hp with h₀|h₁|h₂
  · refine ⟨4,?_⟩
    rintro x ⟨r,s,t,u,-⟩ v
    simp only [v,mul_zero,add_zero] at r s t u
    obtain ⟨p,q,y,z⟩ := four h₀ r s t u
    funext k
    fin_cases k
    · exact p
    · exact q
    · exact y
    · exact z
    · exact v
  · refine ⟨3,?_⟩
    rintro x ⟨r,s,t,-,v⟩ u
    simp only [u,mul_zero,add_zero,sub_zero] at r s t v
    obtain ⟨p,q,y,z⟩ := four h₁ r s t v
    funext k
    fin_cases k
    · exact p
    · exact q
    · exact y
    · exact u
    · exact z
  · refine ⟨2,?_⟩
    rintro x ⟨r,s,-,u,v⟩ t
    simp only [t,mul_zero,add_zero,sub_zero] at r s u v
    obtain ⟨p,q,y,z⟩ := four h₂ r s u v
    funext k
    fin_cases k
    · exact p
    · exact q
    · exact t
    · exact y
    · exact z

theorem injective {a b c d e f g h i j : K}
    (hp : pf a b c e f h ≠ 0 ∨ pf a b d e g i ≠ 0 ∨ pf a c d f g j ≠ 0) :
    ∃ k : Fin 5, ∀ x y : Fin 5 → K,
      radical a b c d e f g h i j x → radical a b c d e f g h i j y →
      x k = y k → x = y := by
  obtain ⟨k,hk⟩ := small hp
  exact ⟨k,fun x y hx hy hxy => sub_eq_zero.mp (hk (x-y) (change hx hy) (sub_eq_zero.mpr hxy))⟩

end QuarticContact
