import Mathlib.Tactic

/-! Coordinate identities for the prefix flag and the base plane cubic.
The bundle pushforwards and valuative deductions are in flag-compactification.md. -/
namespace MF25.FlagCompact
variable {R : Type*} [CommRing R]

theorem prefix_cremona (a b c : R) : 2*(-a)*(-b)-(2*a*b-c)=c := by ring

/-- The determinant of the three low columns in the W° multiplication matrix. -/
theorem centre_cubic (A B h a b d : R) :
    b*(0*(b-A*a)-(d-B*a)*a) - d*(a*(b-A*a)-(d-B*a)*0)
      +(-h*a)*(a*a-0*0) = -a*(a^2*h-a*(b*B+d*A)+2*b*d) := by ring

theorem degree27_head (A B h d₁₀ d₉ : R) :
    let d₇ := h+A*d₉+B*d₁₀-2*A*B
    let p := h+2*d₇+2*A*d₉+2*B*d₁₀+2*d₁₀*d₉
    2*p=6*d₇+3*A*B+(A+2*d₁₀)*(B+2*d₉) := by dsimp; ring

theorem low_flag_square {K : Type*} [Field K] (a b : K)
    (hab : 3*a*b+1=0) (hs : a+b = -2) : 3*(a-b)^2=16 := by
  linear_combination 3*(a+b-2)*hs-4*hab

/-- Only one low coefficient survives as a putative odd generic point;
this identity is used before adjoining any square root. -/
theorem odd_ramification_requires_square {K : Type*} [Field K] [CharZero K]
    (a b : K) (hf : 15*a*b-3*a-3*b-1=0) (hg : 1+3*a*b=0) :
    ∃ z : K, z^2=3 := by
  have hab : 3*a*b+1=0 := by linear_combination hg
  have hs : a+b = -2 := by linear_combination (-1/3:K)*hf + (5/3:K)*hg
  refine ⟨3*(a-b)/4, ?_⟩
  linear_combination (3/16:K)*(low_flag_square a b hab hs)

#print axioms prefix_cremona
#print axioms centre_cubic
#print axioms degree27_head
#print axioms odd_ramification_requires_square
end MF25.FlagCompact
