module

public import LogRank.BrookPrimitive
public import LogRank.BrookStreamEval
public import LogRank.BrookFlux

/-! An exact primitive of each marked functional along the path of inputs. -/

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


variable {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ} {T : ℝ}

/-- For each letter, integrate its marked readout from the current time to the endpoint. -/
structure IntegralData (X Y : ℝ → I → R) (L : R →ₗ[ℝ] ℝ) (T : ℝ)
    (A : ℝ → I → streamRing X →ₗ[ℝ] ℝ) : Prop where
  stop : ∀ i, A T i = 0
  rate : ∀ s i, Tangent (fun a => A a i) (-(streamMark X L s (Y s i))) s

theorem make_integral [FiniteDimensional ℝ R] (hp : P^(d+1) = ⊥)
    (hx : ∀ s, Deep P 1 (X s)) (ht : ∀ s, Tangent X (Y s) s)
    (hu : ∀ t, ∃ u, Tangent Y u t) (L : R →ₗ[ℝ] ℝ) (T : ℝ) :
    ∃ A, IntegralData X Y L T A := by
  let := stream_finite hx hp
  have hc (i : I) (a : streamRing X) :
      Continuous (fun s => streamMark X L s (Y s i) a) := by
    apply stream_product_continuous (fun t => ⟨_,ht t⟩) (u:=fun s => Y s i)
    intro K
    apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨u,h⟩ := hu s
    exact ((h.coord i) K).continuousAt
  choose F he hd using fun i =>
    dual_pinned (fun s => streamMark X L s (Y s i)) (hc i) T
  exact ⟨fun t i => F i t,he,fun t i => hd i t⟩

variable {A : ℝ → I → streamRing X →ₗ[ℝ] ℝ}

omit [Fintype I] in
theorem IntegralData.top (h : IntegralData X Y L T A) (hp : P^(d+1) = ⊥)
    (hy : ∀ s, Deep P 1 (Y s)) {z : streamRing X} (hz : z ∈ streamIdeal X P ^ d)
    (t : ℝ) (i : I) : A t i z = 0 :=
  pinned_zero (f := fun s => A s i) (a:=fun s => streamMark X L s (Y s i))
    (h.stop i) (fun s => h.rate s i)
    (fun s => streamMark_top hp hz ((hy s).mem i) s L) t

theorem IntegralData.short (h : IntegralData X Y L T A) (hp : P^(d+1) = ⊥)
    (hx : ∀ s, Deep P 1 (X s)) (hy : ∀ s, Deep P 1 (Y s)) (M : Matrix I (I × I) ℝ)
    (w σ : I → ℝ) (r c t : ℝ) (i : I) :
    Within (d-1) (picture M d r w σ (streamArg X) (c • A t i)) := by
  apply showAt_cut
  intro n hn
  funext p
  have hz := (((stream_deep hx).chart_pos M d w).tone r σ).word_prod p
  have he := h.top hp hy (Ideal.pow_le_pow_right (show d ≤ n by omega) hz) t i
  rw [tensorRead,wordShift_apply,one_mul,LinearMap.smul_apply,he,smul_zero]
  rfl

end LogRank.Square.Fast.Brook
