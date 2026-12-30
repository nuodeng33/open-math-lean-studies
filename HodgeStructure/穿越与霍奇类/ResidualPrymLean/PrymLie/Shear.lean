/-! Residual symplectic shears and the graph alternatives. -/
namespace PrymLie

section Ring
variable {A : Type} [Lean.Grind.Ring A]

theorem shear_plus (N Y : A) :
    (1+N)*Y*(1-N) = Y + N*Y - Y*N - N*Y*N := by
  grind

theorem shear_minus (N Y : A) :
    (1-N)*Y*(1+N) = Y - N*Y + Y*N - N*Y*N := by
  grind

theorem extract (N Y : A) :
    (1+N)*Y*(1-N) - (1-N)*Y*(1+N) = 2*(N*Y-Y*N) ∧
    2*Y - (1+N)*Y*(1-N) - (1-N)*Y*(1+N) = 2*(N*Y*N) := by
  rw [shear_plus, shear_minus]
  constructor <;> grind

theorem doubled_commutator (N Y : A) :
    Y*(N*Y-Y*N)-(N*Y-Y*N)*Y = 2*(Y*N*Y)-Y*Y*N-N*Y*Y := by
  grind

theorem unit_projection (P : A) (h : P*P=P) :
    (P+1)*(P+1) - 3*(P+1) + 2 = 0 := by
  have hp : (P+1)*(P+1) = P*P + 2*P + 1 := by grind
  rw [hp, h]
  grind

end Ring

section Field
variable {R : Type} [Lean.Grind.Field R]

theorem pair_shift (a b c d u : R)
    (hu : u ≠ 0) (h : u*(a-b) = u*(d-c)) :
    a+c=b+d := by grind

theorem two_coeff (a b : R) (h : 1 - a*b = 0) : a*b=1 ∧ b*a=1 := by grind

theorem cocycle_weights {ι : Type} (c : ι → ι → R) (base : ι)
    (h : ∀ i j k, c i j * c j k = c i k) (hh : ∀ i, c i i = 1) :
    ∃ a : ι → R, (∀ i, a i ≠ 0) ∧ (∀ i j, c i j * a j = a i) := by
  refine ⟨fun i => c i base, fun i => ?_, fun i j => h i j base⟩
  have ht := h i base i
  rw [hh] at ht
  grind

end Field

end PrymLie
