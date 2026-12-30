module

public import LogRank.BrookFluxPair

/-! Produce the polynomial trajectories with no assumptions about a compatible choice of projections. -/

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


variable {Z : Type} [Fintype Z] {f : Coef Z (k+k)}
    {U : Op Z (k+k)} {r : ℝ}

theorem coupled_travel (hf : DegreeLE f k) (hU : U * Uᵀ = 1) (hd : 0 < k+k)
    (hr : r ≠ 0) (T : ℝ) (β : Key Z (k+k) → ℕ) :
    let M := changeProduct U
    let w := fun s i => W T (β i) s
    let σ := fun s i => V (β i) s
    let F := fun s => picture M (k+k) r (w s) (σ s) (letterWord U) (pair₁ f)
    let O := fun s => picture M (k+k) r (w s) (σ s) (letterWord U) (pair₁ (concat f f))
    ∃ A, Travel M (k+k) k r T β F O A := by
  let M := changeProduct U
  let D := letterWord U
  let X := coupledInput M D T β
  let Y := coupledVelocity M D T β
  have hD := letterWord_deep U
  have hm := law_changeProduct hU
  have hx : ∀ s, Deep (positive₂ Z k) 1 (X s) := coupled_deep hD M T β
  have hy : ∀ s, Deep (positive₂ Z k) 1 (Y s) := coupled_velocity_deep hD M T β
  have ht : ∀ s, Tangent X (Y s) s := coupled_velocity hD hd hm T β
  obtain ⟨A,ha⟩ := make_integral (positive₂_pow Z k) hx ht
    (coupled_second hD hd hm T β) (pair₂ f) T
  refine ⟨integralField M (k+k) r T β X A,?_,?_,ha.stop_field _ _ _ _,?_,?_,?_,?_⟩
  · exact fun _ => showAt_pair₁_chart hf hD _ _ _ _ _
  · exact fun t i => ha.short (positive₂_pow Z k) hx hy _ _ _ _ _ t i
  · exact (coupled_end hf hU hd r T β T).symm.trans (coupled_square hf hD hd hm r T β T)
  · exact picture_slope hd (positive₁_pow Z _) hm hD hr T β _
  · intro t i
    have he := ha.field_slope hd (positive₂_pow Z k) hm hx hr β t i
    dsimp only [X,Y] at he
    rw [coupled_source hf hD hd hm hr T β t i] at he
    exact he
  · intro t
    have he := ha.field_change hd (positive₂_pow Z k) hm hx hy ht hr β t
    dsimp only [X] at he
    rw [coupled_end hf hU hd r T β t,coupled_square hf hD hd hm r T β t] at he
    exact he

end LogRank.Square.Fast.Brook
