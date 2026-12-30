import KSFullThetaOffset

namespace KSSeed
open KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def CChange (T : Period → Pair → R2) (i j x : Surface) := T (shift i j x) (localZ i x)

def framed (T : Period → Pair → R2) (g : Surface → R2) (i x : Surface) :=
  CChange T x i x * g x * CChange T i x x

def universal (T : Period → Pair → R2) (g : Surface → R2) (z : Pair) :=
  T (-offset z) (localZ (quotient z) (quotient z)) * g (quotient z) * T (offset z) z

structure Action (T : Period → Pair → R2) : Prop where
  trivial : ∀ z, T 0 z = 1
  plus : ∀ a b z, T (a+b) z = T a (z+displacement b)*T b z
  analytic : ∀ a, ContDiff ℂ ω (fun z => op (T a z))

namespace Action
variable {T : Period → Pair → R2} (h : Action T) (g : Surface → R2)
include h

theorem atCanonical (x : Surface) : universal T g (localZ x x) = g x := by
  rw [universal,canon,atLocal,neg_zero,h.trivial,mul_one,one_mul]

theorem natural (a : Period) (z : Pair) :
    universal T g (z+displacement a) * T a z = T a z * universal T g z := by
  have b := offsetAdd a z
  have c : -offset (z+displacement a) = a+(-offset z) := by rw [←b]; abel
  have d : localZ (quotient z) (quotient z)+displacement (-offset z)=z := by
    have k : displacement (-offset z)+displacement (offset z) = 0 := by
      rw [←displace,neg_add_cancel]
      simp [displacement]
    rw [eq_neg_of_add_eq_zero_left k,offsetVal]
    abel
  rw [universal,universal,projectAdd,c,h.plus,d,mul_assoc,←h.plus,b]
  simp only [mul_assoc]

theorem localFormula (p : Pair) : ∀ᶠ z in 𝓝 p,
    universal T g z =
      T (-offset p) (z+displacement (offset p)) *
        framed T g (quotient p) (quotient z) * T (offset p) z := by
  filter_upwards [overlapNear p,offsetNear p,chartNear p] with z hz a b
  have d : quotient z ∈ overlap (quotient p) (quotient z) := ⟨hz,P.source _⟩
  have e : -offset z = -offset p + shift (quotient z) (quotient p) (quotient z) := by
    rw [flipShift d,←a]
    abel
  have t : quotient z ∈ overlap (quotient z) (quotient p) := ⟨d.2,d.1⟩
  rw [universal,e,h.plus,trans t,add_sub_cancel,←a,h.plus,framed,CChange,CChange,b]
  simp only [mul_assoc]

end Action
end
end KSSeed