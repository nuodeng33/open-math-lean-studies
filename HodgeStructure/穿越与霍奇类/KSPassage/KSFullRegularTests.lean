import KSFullRegularModel

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

abbrev linear (F : V → M →+ N) := ∀ z (r : ℂ) x, F z (r • x)=r • F z x

abbrev localMap (F : V → M →+ N) := Morph (simple M) (simple N) F

variable {F : V → M →+ N}

theorem test (l : linear F) (h : ∀ p x, FiniteAt p (fun z => F z x)) : localMap F :=
  ⟨l,fun v => FiniteAt.apply v l (h _)⟩

theorem fixed (f : M →+ N) (l : ∀ (r : ℂ) x, f (r • x)=r • f x) :
    localMap (fun _ => f) :=
  test (fun _ => l) (fun _ _ => .constant _)

theorem pre (f : localMap F) {ρ : V → V} (r : ContDiff ℂ ω ρ) :
    localMap (fun z => F (ρ z)) :=
  test (fun z => f.scales (ρ z)) (fun p x => FiniteAt.pre r (p:=p) (f.constant (ρ p) x))

theorem extension {T : V → (I →₀ M) →+ N}
    (l : linear T) (h : ∀ p i x, FiniteAt p (fun z => T z (Finsupp.single i x))) :
    localMap T := by
  apply test l
  intro p x
  have e : (fun z => T z x) =
      (fun z => ∑ i ∈ x.support, T z (Finsupp.single i (x i))) := by
    funext z
    rw [←map_sum]
    exact congrArg _ (Finsupp.sum_single x).symm
  rw [e]
  exact sum x.support (fun i z => T z (Finsupp.single i (x i))) (fun i _ => h p i _)

theorem combine {J : Type} (s : Finset J) (f : J → V → M →+ N)
    (h : ∀ i ∈ s, localMap (f i)) : localMap (fun z => ∑ i ∈ s, f i z) := by
  apply test
  · intro z r x
    rw [AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i v => (h i v).scales _ _ _)
  intro p x
  simp only [AddMonoidHom.finsetSum_apply]
  exact sum s _ (fun i v => (h i v).constant _ _)

end
end KSRegular