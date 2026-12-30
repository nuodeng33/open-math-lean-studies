import KSFullSpecializeScalar

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  (p : V) (b : Bool)

theorem natural (q : M →ₗ[ℂ] ℂ) (a : ℂ × ℂ) (x : Box M) :
    D a (fun i => q (x i))=(fun i => q (D a x i)) := by
  funext i
  fin_cases i <;> simp [D]

theorem scalarCriterion {x : V → Period → Box M} (h : regular x)
    (w : ∀ᶠ z in 𝓝 0, ∀ j, D (KSBlock.residual (z+p) b j) (x z j)=0)
    (t : ∀ᶠ z in 𝓝 0, ∀ j ∈ labels (z+p) b, x z j 3=0) (q : M →ₗ[ℂ] ℂ) :
    ∃ y : V → Period → Box ℂ, regular y ∧ ∀ᶠ z in 𝓝 0, ∀ j,
      D (KSBlock.residual (z+p) b j) (y z j) = fun i => q (x z j i) := by
  let f : V → Period → Box ℂ := fun z j i => q (x z j i)
  have a : regular f := by
    apply tuple.mpr
    intro i
    filter_upwards [tuple.mp h i] with z e j
    exact (e j).linear q
  have c : ∀ᶠ z in 𝓝 0, ∀ j, D (KSBlock.residual (z+p) b j) (f z j)=0 := by
    filter_upwards [w] with z e j
    change D _ (fun i => q (x z j i))=_
    rw [natural,e]
    funext i
    exact map_zero q
  apply (singleCriterion p b a c).mpr
  filter_upwards [t] with z e j r
  exact (congrArg q (e j r)).trans (map_zero q)

variable [FiniteDimensional ℂ M]
abbrev dim (M : Type) [AddCommGroup M] [Module ℂ M] := Fin (Module.finrank ℂ M)

def assemble (u : dim M → V → J → Box ℂ) (z : V) (j : J) (i : Fin 4) :=
  ∑ d, u d z j i • Module.finBasis ℂ M d

theorem atComponent (u : dim M → V → J → Box ℂ) (z : V) (j : J) (i : Fin 4) (d : dim M) :
    (Module.finBasis ℂ M).coord d (assemble (M:=M) u z j i)=u d z j i := by
  simp [assemble,map_sum,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply]

theorem regularAssemble (u : dim M → V → J → Box ℂ) (h : ∀ d, regular (u d)) :
    regular (assemble (M:=M) u) := by
  apply tuple.mpr
  intro i
  filter_upwards [eventually_all.mpr (fun d => tuple.mp (h d) i)] with z t j
  exact KSRegular.sum Finset.univ (fun d w => u d w j i • Module.finBasis ℂ M d)
    (fun d _ => FiniteAt.scale (KSRegular.scalarIff.mp (t d j)) (FiniteAt.constant _))

end
end KSSpecialize