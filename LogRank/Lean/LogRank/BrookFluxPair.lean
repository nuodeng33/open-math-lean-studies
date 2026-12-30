module

public import LogRank.BrookIntegralDynamics
public import LogRank.BrookFluxSource
public import LogRank.BrookTwice

/-! Both boundaries of the square come from the same finite word problem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


variable {Z : Type} [Fintype Z] {f : Coef Z (k+k)} {D : I → R₁ Z (k+k)}
    {U : Op Z (k+k)} {T r : ℝ}

theorem coupled_second (hx : Deep (positive₁ Z (k+k)) 1 D) (hd : 0 < k+k)
    (hm : Law M) (T : ℝ) (β : I → ℕ) (t : ℝ) :
    ∃ u, Tangent (coupledVelocity M D T β) u t := by
  obtain ⟨Y,hY,hY'⟩ := path_twice M (k+k) (left Z k ∘ D) (right Z k ∘ D) T β
  have he : coupledVelocity M D T β = Y :=
    funext fun s => (coupled_velocity hx hd hm T β s).unique (hY s)
  rw [he]
  exact hY' t

theorem coupled_square (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 D)
    (hd : 0 < k+k) (hm : Law M) (r T : ℝ) (β : I → ℕ) (t : ℝ) :
    let w := fun i => W T (β i) t
    let σ := fun i => V (β i) t
    let F := picture M (k+k) r w σ D (pair₁ f)
    picture M (k+k) r w σ (coupledInput M D T β t) (pair₂ f) = F*F := by
  dsimp only [picture]
  apply (showAt_within ..).real_ext ((showAt_within ..).mul (showAt_within ..))
  intro g
  rw [Pi.mul_apply]
  simp only [tone,showAt_real_scale,coupledInput,pair₂_path_diagonal hf hx hd hm,
    Complex.ofReal_mul,sq]

theorem coupled_end (hf : DegreeLE f k) (hU : U * Uᵀ = 1)
    (hd : 0 < k+k) (r T : ℝ) (β : Key Z (k+k) → ℕ) (t : ℝ) :
    let M := changeProduct U
    let w := fun i => W T (β i) t
    let σ := fun i => V (β i) t
    picture M (k+k) r w σ (coupledInput M (letterWord U) T β T) (pair₂ f) =
      picture M (k+k) r w σ (letterWord U) (pair₁ (concat f f)) := by
  dsimp only [picture]
  apply (showAt_within ..).real_ext (showAt_within ..)
  intro g
  simp only [tone,showAt_real_scale,coupledInput,W_end,path_letterWord_terminal hU hd,
    pair₂_path_output hf]

end LogRank.Square.Fast.Brook
