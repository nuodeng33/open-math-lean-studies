import KSFullLocaleHomogeneous

namespace KSCrop
open Filter Topology KSRegular KSPin KSLocale
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} {A : Weight M} {p : V} {i : ℤ}

open scoped Classical
omit [Module ℂ M] in
theorem atIndex (D : J → M →+ M) (x : J →₀ M) (j : J) :
    KSLane.total D x j = D j (x j) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y h e => simp only [map_add,add_apply,h,e]
  | single k u =>
    rw [KSLane.totalAt]
    by_cases t : k=j
    · subst k;rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne' t,Finsupp.single_eq_of_ne' t,map_zero]

def keep (s : Finset J) (x : J → M) : J →₀ M :=
  ∑ j ∈ s, Finsupp.single j (x j)

omit [Module ℂ M] in
theorem keepHere (s : Finset J) (x : J → M) (j : J) :
    keep s x j = if j ∈ s then x j else 0 := by
  simp [keep,Finsupp.single_apply]

theorem cropped (s : Finset J) {x : V → J → M} (h : ∀ j, FiniteAt p (fun z => x z j)) :
    FiniteAt p (fun z => keep s (x z)) :=
  KSRegular.sum s (fun j z => Finsupp.single j (x z j))
    (fun j _ => (h j).linear (Finsupp.lsingle j))

theorem selected (s : Finset J) {x : J → M} (h : ∀ j, x j ∈ A i) :
    keep s x ∈ KSLevel.total (fun _ => A) i := by
  intro j
  rw [keepHere]
  split
  · exact h j
  exact Submodule.zero_mem _

end
end KSCrop