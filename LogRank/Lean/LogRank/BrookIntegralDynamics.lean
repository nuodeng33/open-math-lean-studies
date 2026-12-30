module

public import LogRank.BrookIntegralScale
public import LogRank.BrookIntegralChange

/-! The derivative and terminal identity for the integrated marks. -/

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


variable {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ} {T r : ℝ}
    {A : ℝ → I → streamRing X →ₗ[ℝ] ℝ} [FiniteDimensional ℝ R]

omit [FiniteDimensional ℝ R] in
theorem IntegralData.field_slope (h : IntegralData X Y L T A)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : ∀ s, Deep P 1 (X s)) (hr : r ≠ 0) (β : I → ℕ) (t : ℝ) (i : I) :
    let w := fun j => W T (β j) t
    let σ := fun j => V (β j) t
    let Z := integralField M d r T β X A
    Tangent (fun s => Z s i)
      (driver M d r w σ (fun j => b (β j) t) (fun j => v (β j) t) (Z t i) +
       (↑(1 + b (β i) t / 2):ℂ) • Z t i -
       (↑(weightMark r T (β i) t):ℂ) •
          showAt d L (tone r σ (chart M d w (X t))) (Y t i)) t := by
  let := stream_finite hx hp
  have he := drift_picture hd (stream_pow hx hp) hm (stream_deep hx)
    (w:=fun s j => W T (β j) s) (σ:=fun s j => V (β j) s)
    (b:=fun j => b (β j) t) (a:=fun j => v (β j) t)
    (fun j => hasDerivAt_W T (β j) t) (fun j => hasDerivAt_V (β j) t)
    hr (fun j => (V_pos (β j) t).ne') (h.scale_rate β r t i)
  dsimp only
  rw [picture,showAt_sub_test,showAt_scale_test,showAt_scale_test _ _ _ (streamMark X L t (Y t i)),
    showAt_streamMark,
    add_comm,← add_sub_assoc] at he
  exact he

theorem IntegralData.field_change (h : IntegralData X Y L T A)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : ∀ s, Deep P 1 (X s)) (hy : ∀ s, Deep P 1 (Y s))
    (ht : ∀ s, Tangent X (Y s) s) (hr : r ≠ 0) (β : I → ℕ) (t : ℝ) :
    let w := fun j => W T (β j) t
    let σ := fun j => V (β j) t
    picture M d r w σ (X T) L - picture M d r w σ (X t) L =
      fire M d w (nozzle r σ) σ (fun i =>
        (↑√(b (β i) t):ℂ) • integralField M d r T β X A t i) := by
  dsimp only
  simp only [integralField_sqrt]
  exact h.change hd hp hm hx hy ht hr _ (fun j => (V_pos (β j) t).ne') _

theorem picture_slope (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : Deep P 1 x) (hr : r ≠ 0) (T : ℝ) (β : I → ℕ) (L : R →ₗ[ℝ] ℝ) (t : ℝ) :
    let w := fun s j => W T (β j) s
    let σ := fun s j => V (β j) s
    let F := fun s => picture M d r (w s) (σ s) x L
    Tangent F (driver M d r (w t) (σ t) (fun i => b (β i) t) (fun i => v (β i) t)
      (F t)) t := by
  have he := drift_picture hd hp hm hx
    (w:=fun s j => W T (β j) s) (σ:=fun s j => V (β j) s)
    (b:=fun j => b (β j) t) (a:=fun j => v (β j) t)
    (fun j => hasDerivAt_W T (β j) t) (fun j => hasDerivAt_V (β j) t)
    hr (fun j => (V_pos (β j) t).ne') (Tangent.const L)
  simpa only [picture,showAt_zero_test,zero_add] using he

end LogRank.Square.Fast.Brook
