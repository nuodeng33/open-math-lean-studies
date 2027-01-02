module

public import LogRank.CoronaMotion

/-! One integration by parts on a terminal segment, with no integral over a second independent time. -/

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

open Set

theorem rms_add (d : ℕ) (F G : FieldOf I) :
    rms d (F+G) ≤ rms d F + rms d G := by
  refine rms_dual (add_nonneg (rms_nn d _) (rms_nn d _)) fun H => ?_
  rw [map_add,add_mul]
  exact add_le_add (scalar_le d F H) (scalar_le d G H)

theorem crossing [FiniteDimensional ℝ R]
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M) (hx : ∀ s, Deep P 1 (X s))
    (hy : ∀ s, Deep P 1 (Y s)) (ht : ∀ s, Tangent X (Y s) s)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0)
    (w p : I → ℝ) (L : R →ₗ[ℝ] ℝ)
    {e f z c a : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : t ≤ a) (hT : a ≤ T)
    (h₀ : ∀ s ∈ Icc t a, rms d (hop M d r w v (view M d r w v L (X s)) (Y s)) ≤
      e * race c t s)
    (h₁ : rms d (hop M d r w v (view M d r w v L (X a)) (gap p X T a)) ≤ z)
    (h₂ : ∀ s ∈ Icc a T,
      let U := view M d r w v L (X s)
      rms d (hop M d r w v U (Y s - tint p (Y s))) +
        rms d (twice M d r w v U (gap p X T s) (Y s)) ≤ f * race c t s) :
    rms d (picture M d r w v (X T) L - picture M d r w v (X t) L) ≤
      e/c + z + f/c := by
  let U (s : ℝ) := view M d r w v L (X s)
  let F (s : ℝ) := picture M d r w v (X s) L
  let G := corrected M d r w v L p X T
  let H := hop M d r w v (U a) (gap p X T a)
  have hF : rms d (F a-F t) ≤ e/c := travel hc he le_rfl ha
    (p := F) (q := fun s => hop M d r w v (U s) (Y s))
    (fun s _ => input_picture hd hp hm hx (ht s) (hy s) hr w hv L) h₀
  have hG : rms d (G T-G a) ≤ f/c := by
    apply travel hc hf ha hT (q := fun s => hop M d r w v (U s) (Y s - tint p (Y s)) +
      twice M d r w v (U s) (gap p X T s) (Y s))
    · exact fun s _ => corrected_slope hd hp hm hx (ht s) (hy s) hr w hv L p T
    exact fun s hs => (rms_add ..).trans (h₂ s hs)
  have hv₁ : G T = F T := final_value p
  have hv₂ : G a = F a + H := rfl
  have hs : F T - F t = (F a-F t + H) + (G T-G a) := by
    rw [hv₁,hv₂]
    abel
  change rms d (F T - F t) ≤ _
  rw [hs]
  exact (rms_add ..).trans (add_le_add ((rms_add ..).trans (add_le_add hF h₁)) hG)

end LogRank.Corona
