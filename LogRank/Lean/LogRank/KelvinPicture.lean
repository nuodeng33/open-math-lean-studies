module

public import LogRank.KelvinBase
public import LogRank.BrookFlux

/-! Fixed heat is absorbed by the second substitution in each polynomial observable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

variable {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R} {x : I → R}

def trajectory (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (x : I → R) (L : R →ₗ[ℝ] ℝ) (t : ℝ) :=
  picture M d r (fun i => W T (β i) t) (fun i => V (β i) t) x L

theorem tint_showAt (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (a : I → ℝ) (f : R) :
    Celsius.tintField a (showAt d L z f) = showAt d L (tint a z) f := by
  apply (Celsius.within_tint a (showAt_within ..)).real_ext (showAt_within ..)
  intro y
  rw [Celsius.tintField,showAt_real]
  have he : (fun i => (a i:ℂ)*(y i:ℂ)) = fun i => ((a i*y i:ℝ):ℂ) :=
    funext fun _ => (Complex.ofReal_mul _ _).symm
  rw [he,showAt_real]
  simp only [tint,smul_smul,mul_comm (a _)]

theorem warm_trajectory (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (x : I → R) (L : R →ₗ[ℝ] ℝ) (c t : ℝ) :
    warm β c t (trajectory M d r T β x L t) =
      picture M d r (fun i => W T (β i) t) (fun i => sigma c (β i) t) x L := by
  rw [warm,Celsius.heat,trajectory,picture,picture,tint_showAt]
  refine congrArg (fun y => showAt d L y 1) ?_
  funext i
  rw [tint,tone_unpack,tone_unpack,smul_smul,sigma]
  congr 1
  ring

theorem within_trajectory (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (x : I → R) (L : R →ₗ[ℝ] ℝ) (t : ℝ) :
    Within d (trajectory M d r T β x L t) := showAt_within ..

theorem trajectory_free [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) (hx : Deep P 1 x) (hr : r ≠ 0)
    (T : ℝ) (β : I → ℕ) (L : R →ₗ[ℝ] ℝ) (c : ℝ) :
    Free M d r T β c (trajectory M d r T β x L) := by
  intro t
  simp only [warm_trajectory]
  have he := drift_picture hd hp hm hx
    (w:=fun s j => W T (β j) s) (σ:=fun s j => sigma c (β j) s)
    (b:=fun j => b (β j) t) (a:=fun j => rate c (β j) t)
    (fun j => hasDerivAt_W T (β j) t) (fun j => sigma_slope c (β j) t)
    hr (fun j => (sigma_pos c (β j) t).ne') (Tangent.const L)
  simpa only [drive,picture,showAt_zero_test,zero_add] using he

end LogRank.Kelvin
