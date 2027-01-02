module

public import LogRank.CoronaLinear

/-! Separate motion of a mark from motion of its base point while keeping the observing time fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corona

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t r T : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}
    {w τ v : I → ℝ} {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ}

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]

theorem marked_slope {a : ℝ → E} {b : E} {U : ℝ → E →ₗ[ℝ] F}
    {V : E → F} (ha : Tangent a b t)
    (hu : ∀ x, Tangent (fun s => U s x) (V x) t) :
    Tangent (fun s => U s (a s)) ((U t) b + V (a t)) t := by
  let e := Module.finBasis ℝ E
  have he (x : E) (s) : ∑ i, e.coord i x • U s (e i) = U s x := by
    change (∑ i, e.repr x i • U s (e i)) = U s x
    simp only [← map_smul,← map_sum,e.sum_repr]
  have h₀ : Tangent (fun s => ∑ i, e.coord i (a s) • U s (e i))
      (∑ i, (e.coord i b • U t (e i) + e.coord i (a t) • V (e i))) t :=
    Tangent.sum fun i _ => (hu _).smul (ha (e.coord i))
  have h₁ : Tangent (fun s => ∑ i, e.coord i (a t) • U s (e i))
      (∑ i, e.coord i (a t) • V (e i)) t :=
    Tangent.sum fun i _ => (hu _).scale _
  simp only [he,sum_add_distrib] at h₀ h₁
  intro L
  rw [map_add]
  have hz := (h₁ L).unique (hu (a t) L)
  rw [← hz,← map_add]
  exact h₀ L
end

def view (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (L : R →ₗ[ℝ] ℝ) (x : I → R) :=
  display d L (tone r v (chart M d w x))

theorem plain (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (L : R →ₗ[ℝ] ℝ) (x : I → R) (c : R) :
    view M d r w v L x c = showAt d L (tone r v (chart M d w x)) c := rfl

theorem fixed_slope [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) (hx : ∀ s, Deep P 1 (X s)) (ht : Tangent X y t)
    (hy : Deep P 1 y) (hr : r ≠ 0) (w : I → ℝ) (hv : ∀ i, v i ≠ 0)
    (L : R →ₗ[ℝ] ℝ) {a : ℝ → R} {b : R} (ha : Tangent a b t) :
    let U := fun s => view M d r w v L (X s)
    Tangent (fun s => U s (a s))
      (U t b + fire M d w (nozzle r v) v
        (fun i => U t (a t * (r • tint w y) i))) t := by
  intro U
  apply marked_slope (U := U) (V := fun c =>
    fire M d w (nozzle r v) v (fun i => U t (c * (r • tint w y) i))) ha
  intro c
  have hs := input_picture hd hp hm hx ht hy hr w hv (wordShift L c)
  simpa only [U,plain,picture,showAt_shift,mul_one] using hs

end LogRank.Corona
