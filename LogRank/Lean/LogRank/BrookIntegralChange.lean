module

public import LogRank.BrookIntegral
public import LogRank.BrookFixFire

/-! The same marked functional controls the whole change from the diagonal to the endpoint. -/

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
    {A : ℝ → I → streamRing X →ₗ[ℝ] ℝ}

omit [Fintype I] in
theorem IntegralData.delta (h : IntegralData X Y L T A) (r t s : ℝ) (i : I) :
    Tangent (fun u => r • (A t i - A u i)) (r • streamMark X L s (Y s i)) s := by
  have hd := ((Tangent.const (A t i)).sub (h.rate s i)).scale r
  simpa only [zero_sub,neg_neg] using hd

omit [Fintype I] in
theorem streamMark_scale (X : ℝ → I → R) (L : R →ₗ[ℝ] ℝ) (t c : ℝ) (u : R) :
    c • streamMark X L t u = streamMark X L t (c • u) := by
  ext a
  simp only [LinearMap.smul_apply,streamMark_apply,smul_mul_assoc,map_smul]

theorem IntegralData.change [FiniteDimensional ℝ R] (h : IntegralData X Y L T A)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : ∀ s, Deep P 1 (X s)) (hy : ∀ s, Deep P 1 (Y s))
    (ht : ∀ s, Tangent X (Y s) s) {r : ℝ} (hr : r ≠ 0)
    (w : I → ℝ) {σ : I → ℝ} (hv : ∀ i, σ i ≠ 0) (t : ℝ) :
    picture M d r w σ (X T) L - picture M d r w σ (X t) L =
      fire M d w (nozzle r σ) σ
        (fun i => picture M d r w σ (streamArg X) ((r*w i) • A t i)) := by
  let F := fun s => picture M d r w σ (X s) L
  let Y₁ := fun s => fire M d w (nozzle r σ) σ
    (fun i => showAt d L (tone r σ (chart M d w (X s))) ((r • tint w (Y s)) i))
  let B := fun s i => (r*w i) • (A t i - A s i)
  let G := fun s => fire M d w (nozzle r σ) σ
    (fun i => picture M d r w σ (streamArg X) (B s i))
  have hF (s) : Tangent F (Y₁ s) s := input_picture hd hp hm hx (ht s) (hy s) hr w hv L
  have hG (s) : Tangent G (Y₁ s) s := by
    have he := Tangent.fixed_fire (A:=B) (u:=fun i => (r*w i) • streamMark X L s (Y s i))
      (((stream_deep hx).chart_pos M d w).tone r σ) (stream_pow hx hp)
      (fun i => h.delta _ t s i) M w (nozzle r σ) σ
    simp only [streamMark_scale,showAt_streamMark] at he
    simpa only [G,picture,Y₁,Pi.smul_apply,tint,smul_smul] using he
  have hb : G t = 0 := by
    simp only [G,B,sub_self,smul_zero,picture,showAt_zero_test,fire_null]
  have he := Tangent.same_change hF hG T t
  rw [hb,sub_zero] at he
  simpa only [F,G,B,h.stop,sub_zero] using he

end LogRank.Square.Fast.Brook
