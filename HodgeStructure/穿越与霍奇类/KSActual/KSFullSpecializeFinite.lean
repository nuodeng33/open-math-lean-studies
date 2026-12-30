import KSFullSpecializeVector

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem complete (p : V) (b : Bool) {x : V → Period → Box M} (h : regular x)
    (w : ∀ᶠ z in 𝓝 0, ∀ j, D (KSBlock.residual (z+p) b j) (x z j)=0) :
    (∃ y, regular y ∧ ∀ᶠ z in 𝓝 0, ∀ j,
      D (KSBlock.residual (z+p) b j) (y z j)=x z j) ↔
    ∀ᶠ z in 𝓝 0, ∀ j ∈ labels (z+p) b, x z j 3=0 := by
  constructor
  · rintro ⟨y,_,a⟩
    filter_upwards [a] with z t j e
    have d : KSBlock.residual (z+p) b j = 0 := sub_eq_zero.mpr e
    rw [←t j,d]
    simp [D]
  intro t
  let B := Module.finBasis ℂ M
  choose u c m using fun d => scalarCriterion p b h w t (B.coord d)
  refine ⟨_,regularAssemble (M:=M) u c,?_⟩
  filter_upwards [eventually_all.mpr m] with z r j
  funext i
  apply B.repr.injective
  apply Finsupp.ext
  intro d
  let f := KSBlock.residual (z+p) b j
  have e : (fun l => B.coord d (assemble (M:=M) u z j l))=u d z j :=
    funext fun l => atComponent (M:=M) u z j l d
  have q := natural (B.coord d) f (assemble (M:=M) u z j)
  rw [e,r d j] at q
  exact (congrFun q i).symm

end
end KSSpecialize