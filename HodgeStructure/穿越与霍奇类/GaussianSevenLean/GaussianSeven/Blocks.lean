/-! Equalities of orbit weights and the degree obstruction to positive regrouping. -/
namespace GaussianSeven

theorem block_eq {I : Type} (a : I → Int) (d n b : Int)
    (h : ∀ i, d*n-2*a i+b=0) (i j : I) : a i = a j := by
  have hu := h i
  have hv := h j
  omega

theorem total_eq {I : Type} (a : I → Int) (d n b q : Int)
    (h : ∀ i, d*n-2*a i+b=0)
    (i j : I) (e : n=q*a i) : b= -(d*q-2)*a j := by
  have hij := block_eq a d n b h i j
  have hi := h i
  grind

def cubic (m : Nat) := m*m*(m*m+1)*(m*m+2)/6
def seventh (m : Nat) := m*(m+1)*(m+2)*(m+3)*(m+4)*(m+5)*(m+6)/5040

theorem comparison : cubic 819 + 12635439320439 = seventh 819 := by decide

theorem degree_obstruction (a : Nat)
    (h : a + seventh 819 = cubic 819) : False := by
  have he := comparison
  omega

theorem second_ungraded {R : Type} [Lean.Grind.CommRing R] (u : R) :
    u^2 - 2 + 120*u + 540 = (u+2)^2 + 116*(u+2) + 302 := by grind

end GaussianSeven
