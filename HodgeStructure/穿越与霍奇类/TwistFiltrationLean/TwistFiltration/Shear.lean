/-! Rank-one differences produced by shears, and their common kernel. -/
namespace TwistFiltration

variable {R I : Type} [Lean.Grind.Field R]

theorem transported (a t f : R) : (a+t)*f-a*f=t*f := by grind

theorem shear_value (a t z w x y : R) :
    (a+t)*(z*x-w*y)-a*(z*x-w*y)=t*(z*x-w*y) :=
  transported a t (z*x-w*y)

theorem recover_factor (a b x y : R) (ha : a ≠ 0) (h : b*x-a*y = 0) :
    y=b*(x/a) := by grind

theorem full_support (z x : I → R) (i : I) (hi : z i ≠ 0)
    (h : ∀ j, j ≠ i → z j*x i-z i*x j=0) :
    ∃ c : R, ∀ j, x j=z j*c := by
  refine ⟨x i/z i, fun j => ?_⟩
  apply recover_factor (z i) (z j) (x i) (x j) hi
  by_cases e : j=i
  · subst j
    grind
  · exact h j e

theorem pair_support (z x : I → R) (i k : I) (hi : z i ≠ 0)
    (hz : z k = -z i) (hx : x k = -x i)
    (h : ∀ j, j ≠ i → j ≠ k → z j*x i-z i*x j=0) :
    ∃ c : R, ∀ j, x j=z j*c := by
  apply full_support z x i hi
  intro j ne
  by_cases e : j=k
  · subst j
    grind
  · exact h j ne e

theorem kill_output (d r : R) (hr : r ≠ 0) (h : d*r=0) :
    d=0 := by grind

theorem scalar_on_spanning_lines (D F A : I → I → R) (u : I → I) (s : R)
    (h : ∀ i j k, (D i j-s*A i j)*F j k=0)
    (hne : ∀ j, F j (u j) ≠ 0) : ∀ i j, D i j=s*A i j := by
  intro i j
  have hk := kill_output (D i j-s*A i j) _ (hne j) (h i j (u j))
  grind

end TwistFiltration
