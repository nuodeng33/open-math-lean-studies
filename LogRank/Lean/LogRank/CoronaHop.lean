module

public import LogRank.CoronaFixed

/-! An arbitrary moving input mark. Its derivative is a second creation and an explicit change of the mark. -/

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

theorem fire_within {F : I → FieldOf I} (hf : ∀ i, Within k (F i)) :
    Within (1+k) (fire M d w τ v F) := by
  refine Within.sum _ fun i _ => (Within.var i).mul (Within.smul ?_ (v i))
  exact Within.sum _ fun n _ => Within.sum _ fun j _ => Within.sum _ fun p _ =>
    ((ConstantOp.word p).within (hf j)).smul _

def hop (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (U : R →ₗ[ℝ] FieldOf I) (z : I → R) :=
  fire M d w (nozzle r v) v (fun i => U ((r • tint w z) i))

def twice (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (U : R →ₗ[ℝ] FieldOf I) (z y : I → R) :=
  fire M d w (nozzle r v) v (fun i =>
    fire M d w (nozzle r v) v (fun j => U ((r • tint w z) i * (r • tint w y) j)))

theorem hop_slope [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) (hx : ∀ s, Deep P 1 (X s)) (ht : Tangent X y t)
    (hy : Deep P 1 y) (hr : r ≠ 0) (w : I → ℝ) (hv : ∀ i, v i ≠ 0)
    (L : R →ₗ[ℝ] ℝ) {Z : ℝ → I → R} {z : I → R} (hz : Tangent Z z t) :
    let U := fun s => view M d r w v L (X s)
    Tangent (fun s => hop M d r w v (U s) (Z s))
      (hop M d r w v (U t) z + twice M d r w v (U t) (Z t) y) t := by
  intro U
  let A := fun i => U t ((r • tint w z) i)
  let B := fun i => fire M d w (nozzle r v) v
    (fun j => U t ((r • tint w (Z t)) i * (r • tint w y) j))
  have hu (s) (u : R) : Within d (U s u) := showAt_within ..
  have ha : ∀ i, Within (1+d) (A i) := fun _ => (hu _ _).mono (by omega)
  have hb : ∀ i, Within (1+d) (B i) := fun _ => fire_within fun _ => hu _ _
  change Tangent _ (fire M d w (nozzle r v) v A + fire M d w (nozzle r v) v B) t
  rw [← fire_add ha hb]
  exact fire_slope (A := fun s i => U s ((r • tint w (Z s)) i)) (G := A+B)
    (fun i => fixed_slope hd hp hm hx ht hy hr w hv L (((hz.coord i).scale (w i)).scale r))
    (fun _ _ => (hu _ _).mono (by omega)) (fun i => (ha i).add (hb i)) M d w (nozzle r v) v

end LogRank.Corona
