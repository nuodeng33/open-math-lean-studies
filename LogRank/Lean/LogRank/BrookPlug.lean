module

public import LogRank.BrookObservablePart
public import LogRank.BrookResolveSum

/-! Exact contraction of each word of differentiated observables. -/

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


variable {r : ℝ} {v : I → ℝ}

omit [Fintype I] in
def tone (r : ℝ) (v : I → ℝ) (x : I → R) : I → R := r • tint v x

omit [Fintype I] in
theorem Deep.tone (hx : Deep P n x) (r : ℝ) (v : I → ℝ) :
    Deep P n (Brook.tone r v x) := (hx.tint_of v).scale r

omit [Fintype I] in
theorem tone_unpack (r : ℝ) (v : I → ℝ) (x : I → R) (i : I) :
    tone r v x i = (r*v i) • x i := smul_smul r (v i) (x i)

omit [Fintype I] in
theorem tone_word (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0)
    (x : I → R) (p : Tape I n) :
    (∏ j, nozzle r v (p j)) • (∏ j, tone r v x (p j)) = ∏ j, x (p j) := by
  simp only [Algebra.smul_def,map_prod,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def,tone_unpack,smul_smul,nozzle,inv_mul_cancel₀ (mul_ne_zero hr (hv _)),
    one_smul]

theorem treat_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ) (A : BranchMap I n)
    (u : I → R) (o : I) :
    treat A (nozzle r v) (fun i => showAt d L (tone r v x) (u i)) o =
      showAt d L (tone r v x) (response A x u o) := by
  rw [treat,response,showAt_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [showAt_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [wordPart_showAt (hx.tone r v) hp,← showAt_smul,mul_smul,← mul_smul_comm,
    tone_word hr hv]

theorem shift_display (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (u : I → R) (o : I) :
    shift M d w (nozzle r v) (fun i => showAt d L (tone r v x) (u i)) o =
      showAt d L (tone r v x) (resolve M d w x u o) := by
  rw [shift,resolve,Finset.sum_apply,showAt_sum]
  exact sum_congr rfl fun _ _ => treat_display hx hp hr hv _ _ _ _

theorem resolve_scale (M : Matrix I (I × I) ℝ) (d : ℕ) (w : I → ℝ)
    (x y : I → R) (r : ℝ) : resolve M d w x (r • y) = r • resolve M d w x y := by
  funext i
  simp only [resolve,response,Finset.sum_apply,Pi.smul_apply,smul_mul_assoc,smul_sum,
    smul_comm r]

end LogRank.Square.Fast.Brook
