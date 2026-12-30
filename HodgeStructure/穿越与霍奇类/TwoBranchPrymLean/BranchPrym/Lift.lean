/-! Corrections on a two-step quotient and the cyclic chain of components. -/
namespace BranchPrym

section
variable {R : Type} [Lean.Grind.CommRing R]

theorem central_shift (h d u v : R)
    (h1 : h-d = v) (h2 : d+u*h=v) : 2*d=(1-u)*h := by grind

theorem sign_shear (x y t : R) (h : x+t=y) :
    x-t-y = -2*t := by grind

end

section
variable {A : Type} [Lean.Grind.Ring A]
attribute [local instance] Lean.Grind.Semiring.natCast

theorem cube (N : A) (hz : N*N*N=0) (h : (Nat.cast 3 : A)=0) :
    (1+N)^3=1 := by
  have eq : (1+N)^3=1+3*N+3*(N*N)+N*N*N := by grind
  have hh : (3:A)=0 := by grind
  rw [eq,hz,hh]
  grind

theorem fifth (N : A) (hz : N*N*N=0) (h : (Nat.cast 5 : A)=0) :
    (1+N)^5=1 := by
  have eq : (1+N)^5=1+5*N+10*(N*N)+(10+5*N+N*N)*(N*N*N) := by grind
  have hh : (5:A)=0 := by grind
  have hk : (10:A)=0 := by
    have g : (10:A)=5+5 := by grind
    rw [g,hh]
    grind
  rw [eq,hz,hh,hk]
  grind

end

theorem endpoint (p : Int) :
    1+(p-1)-2*0=p ∧ p-2+0-2*(p-1) = -p := by omega

theorem interior (i : Int) : (i-1)+(i+1)-2*i=0 := by omega

theorem wrap (p : Int) : 0-(p-1) + p = 1 := by omega

end BranchPrym
