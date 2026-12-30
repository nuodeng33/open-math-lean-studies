module

public import LogRank.BrookObservableDiff

/-! Identify the derivative on real arguments, then extend to all complex arguments. -/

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


theorem Tangent.upcast {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v t) :
    Tangent (fun s => (f s : ℂ)) (v:ℂ) t := by
  simpa only [smul_zero,add_zero,Complex.real_smul,mul_one] using
    (Tangent.const (1:ℂ)).smul h

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.mem (hx : Deep P 1 x) (i : I) : x i ∈ P := by
  simpa only [pow_one] using hx i

theorem Deep.contract (hx : Deep P 1 x) (g : I → ℝ) : ∑ i, g i • x i ∈ P := by
  refine P.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hx.mem i)

def marks (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) (h : I → R) : FieldOf I :=
  ∑ i, variableAt i * showAt d L z (c*h i)

theorem marks_within (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) (h : I → R) :
    Within (1+d) (marks d L z c h) :=
  Within.sum _ fun i _ => (Within.var i).mul (showAt_within ..)

theorem marks_real (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) (h : I → R)
    (g : I → ℝ) :
    marks d L z c h (fun i => (g i:ℂ)) =
      (L (c * (shortExp d (∑ i, g i • z i) * ∑ i, g i • h i)) : ℂ) := by
  simp only [marks,Finset.sum_apply,Pi.mul_apply,variableAt,showAt_real,
    Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact sum_congr rfl fun i _ => by rw [mul_assoc,mul_comm (h i)]

variable [FiniteDimensional ℝ R]

theorem showAt_tangent {a : ℝ → I → R} {u : I → R}
    {e : ℝ → R →ₗ[ℝ] ℝ} {v : R →ₗ[ℝ] ℝ}
    (he : Tangent e v t) (h : Tangent a u t) (hp : P^(d+1) = ⊥)
    (ha : Deep P 1 (a t)) (hu : Deep P 1 u) (c : R) :
    Tangent (fun s => showAt d (e s) (a s) c)
      (showAt d v (a t) c + marks d (e t) (a t) c u) t := by
  obtain ⟨F,hF,hd⟩ := tangent_display_exists he h c d
  suffices F = showAt d v (a t) c + marks d (e t) (a t) c u by rwa [← this]
  apply hF.real_ext (((showAt_within ..).mono (show d ≤ 1+d by omega)).add
    (marks_within ..))
  intro g
  have ht : Tangent (fun s => ∑ i, g i • a s i) (∑ i, g i • u i) t :=
    Tangent.sum fun i _ => (h.coord i).scale (g i)
  have hs := (Tangent.const c).mul (ht.exp_of hp (ha.contract g) (hu.contract g))
  have hh := Tangent.upcast (he.eval hs)
  simp only [zero_mul,zero_add,Complex.ofReal_add] at hh
  have hq := hd.map (LinearMap.proj (R := ℝ) (φ := fun _ : I → ℂ => ℂ)
    (fun i => (g i:ℂ)))
  simp only [LinearMap.proj_apply,showAt_real] at hq
  rw [Pi.add_apply,marks_real,showAt_real]
  exact hq.unique hh

end LogRank.Square.Fast.Brook
