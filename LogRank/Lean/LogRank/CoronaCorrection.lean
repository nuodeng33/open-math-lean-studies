module

public import LogRank.CoronaHop

/-! Eliminate an arbitrary set of first variations by one endpoint correction. Its price is the second variation. -/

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

def gap (p : I → ℝ) (X : ℝ → I → R) (T s : ℝ) := tint p (X T-X s)

omit [Fintype I] in
theorem gap_entry (p : I → ℝ) (X : ℝ → I → R) (T s : ℝ) (i : I) :
    gap p X T s i = p i • (X T i-X s i) := rfl

theorem gap_slope (ht : Tangent X y t) (p : I → ℝ) (T : ℝ) :
    Tangent (gap p X T) (-tint p y) t := by
  apply Tangent.of_pi
  intro i
  simpa only [gap_entry,Pi.neg_apply,tint,zero_sub,smul_neg] using
    ((Tangent.const (X T i)).sub (ht.coord i)).scale (p i)

def corrected (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (L : R →ₗ[ℝ] ℝ) (p : I → ℝ) (X : ℝ → I → R) (T s : ℝ) :=
  picture M d r w v (X s) L + hop M d r w v (view M d r w v L (X s)) (gap p X T s)

theorem final_value (p : I → ℝ) :
    corrected M d r w v L p X T T = picture M d r w v (X T) L := by
  simp only [corrected,hop,gap_entry,tint,Pi.smul_apply,sub_self,smul_zero,
    map_zero,fire_null,add_zero]

theorem hop_plus (p : I → ℝ) :
    let U := view M d r w v L x
    hop M d r w v U y + hop M d r w v U (-tint p y) = hop M d r w v U (y-tint p y) := by
  intro U
  have hu (a : R) : Within d (U a) := showAt_within ..
  unfold hop
  rw [← fire_add (fun i => hu _) (fun i => hu _)]
  apply congrArg (fire M d w (nozzle r v) v)
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,tint,Pi.sub_apply,Pi.neg_apply,smul_sub,
    smul_neg,map_neg,map_sub]
  rfl

theorem corrected_slope [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) (hx : ∀ s, Deep P 1 (X s)) (ht : Tangent X y t)
    (hy : Deep P 1 y) (hr : r ≠ 0) (w : I → ℝ) (hv : ∀ i, v i ≠ 0)
    (L : R →ₗ[ℝ] ℝ) (p : I → ℝ) (T : ℝ) :
    let U := view M d r w v L (X t)
    Tangent (corrected M d r w v L p X T)
      (hop M d r w v U (y-tint p y) + twice M d r w v U (gap p X T t) y) t := by
  intro U
  rw [← hop_plus,add_assoc]
  exact (input_picture hd hp hm hx ht hy hr w hv L).add
    (hop_slope hd hp hm hx ht hy hr w hv L (gap_slope ht p T))

end LogRank.Corona
